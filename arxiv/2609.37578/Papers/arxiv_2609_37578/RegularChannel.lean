module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bolin Wu, Quan D. Bui, Kai Niu, Van Khu Vu,
   Shuche Wang, "Order-Optimal Systematic Permutation Codes for Correcting t Deletions",
   arXiv:2609.37578 (v1), https://arxiv.org/abs/2609.37578. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_37578.Basic
public import Papers.arxiv_2609_37578.OuterChannel
public import Papers.arxiv_2609_37578.MultipermBase
public import Papers.arxiv_2609_37578.RegularOuter

/-!
# Regular Multipermutation Channel Bridges and $\lambda > t$ Coincidence

Formalizes the common regular PID output lemma, regular redundancy parameters, the
$\lambda = 1$ permutation equivalence bridge, and the $\lambda > t$ PID-to-SID channel coincidence
from Section 5.6 (`\subsection{Regular Profiles and the PID-to-SID Transition}`,
) of *Order-Optimal Systematic Permutation Codes for Correcting
$t$ Deletions* (`arXiv:2609.37578v1`).

## Main declarations

- Common regular PID output (`mp:lem:regular-common-data-pid`): `regular_common_data_pid`,
  `regular_common_data_pid_le`.
- Redundancy parameters and $\lambda = 1$ bridge (`mp:subsec:regular`): `regEta`,
  `maxVanishCard_regProfile_le`, `maxVanishCard_regProfile_eq`,
  `hasSingletonClass_regProfile_eq_zero`, `regSIDBlocks`, `regSIDRedundancy`,
  `five_mul_le_regSIDRedundancy`, `regPIDBlocks`, `regPIDRedundancy`, `regPIDBlocks_eq`,
  `regPIDRedundancy_eq`, `regPIDRedundancy_eq_regSIDRedundancy_of_lt`,
  `five_mul_add_two_eta_le_regPIDRedundancy`, `regCast`, `regOnePermEquiv`,
  `filterSeq_regOnePermEquiv_cast`, `mpSIDDescendantsLe_regCast_iff`,
  `mpSIDDescendantsLe_regOnePermEquiv_symm_iff`, `mpPIDDescendantsLe_regCast_iff`,
  `mpPIDDescendantsLe_regOnePermEquiv_symm_to_perm`.
- PID-to-SID channel coincidence for $\lambda > t$ (`mp:thm:strict-regular`):
  `strictRegChannel_mpDelPID_eq_map`, `strictRegChannel_pidDescendantsLe_eq_image`,
  `strictRegChannel_isMPPIDCode_iff_isMPSIDCode`.

## Source correspondence

- `main_paper/multipermutation.tex` (`mp:subsec:regular`, `mp:lem:regular-common-data-pid`,
  `mp:thm:strict-regular`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_37578

/-! ### 1. Common Regular PID Output (`mp:lem:regular-common-data-pid`) -/

private lemma mstd_lt_regDataClass_iff {k s l : ℕ} (u : Fin l → Fin (k + s)) (i : Fin l) :
    mstd u i < ((Finset.univ.image u).filter fun b : Fin (k + s) ↦ b.val < k).card ↔
      (u i).val < k := by
  set D := (Finset.univ.image u).filter fun b : Fin (k + s) ↦ b.val < k
  rw [mstd_apply]
  constructor
  · intro hlt
    by_contra hge
    have hsub : D ⊆ (Finset.univ.image u).filter (· < u i) := fun b hb ↦ by
      rcases Finset.mem_filter.mp hb with ⟨hbU, hbk⟩
      exact Finset.mem_filter.mpr ⟨hbU, Fin.lt_def.mpr (by omega)⟩
    exact absurd (Finset.card_le_card hsub) (not_le_of_gt hlt)
  · intro hlt
    refine Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨fun b hb ↦ ?_, fun heq ↦ ?_⟩)
    · rcases Finset.mem_filter.mp hb with ⟨hbU, hbu⟩
      exact Finset.mem_filter.mpr ⟨hbU, lt_trans (Fin.lt_def.mp hbu) hlt⟩
    · have hui : u i ∈ D :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem u (Finset.mem_univ i), hlt⟩
      rw [← heq] at hui
      exact lt_irrefl (u i) (Finset.mem_filter.mp hui).2

private lemma mem_ofFn_mstd_of_lt_card {α : Type*} [LinearOrder α] {l : ℕ} (u : Fin l → α)
    {c : ℕ} (hc : c < (Finset.univ.image u).card) : c ∈ List.ofFn (mstd u) := by
  set S := Finset.univ.image u
  have hbS : S.orderEmbOfFin rfl ⟨c, hc⟩ ∈ S := Finset.orderEmbOfFin_mem S rfl ⟨c, hc⟩
  obtain ⟨i, _, hui⟩ := Finset.mem_image.mp hbS
  refine List.mem_ofFn.mpr ⟨i, ?_⟩
  rw [mstd_apply, show u i = S.orderEmbOfFin rfl ⟨c, hc⟩ from hui,
    card_filter_lt_eq_rank S hbS]
  exact congrArg Fin.val ((S.orderIsoOfFin rfl).symm_apply_apply ⟨c, hc⟩)

private lemma mstd_eq_self_of_forall_lt_mem {l a₀ : ℕ} (w : Fin l → ℕ)
    (hlt : ∀ j : Fin l, w j < a₀) (hsurj : ∀ c < a₀, ∃ j : Fin l, w j = c) :
    mstd w = w := by
  have himg : Finset.univ.image w = Finset.range a₀ := by
    ext c; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ hlt j, hsurj c⟩
  funext j
  rw [mstd_apply, himg, show (Finset.range a₀).filter (· < w j) = Finset.range (w j) by
    ext c; simp only [Finset.mem_filter, Finset.mem_range]
    have := hlt j; omega, Finset.card_range]

private lemma ofFn_comp_finCongr {α : Type*} {a b : ℕ} (h : a = b) (f : Fin b → α) :
    List.ofFn (f ∘ finCongr h) = List.ofFn f := by
  subst h; rfl

private lemma filterSeq_eq_ofFn_subseq'' {α : Type*} {m : ℕ} (f : Fin m → α) (P : α → Prop)
    [DecidablePred P] :
    filterSeq f P =
      List.ofFn (subseq f (Finset.univ.filter fun i : Fin m ↦ P (f i))) := by
  have hsort : (Finset.univ.filter fun i : Fin m ↦ P (f i)).sort (· ≤ ·) =
      (List.finRange m).filter (fun i ↦ decide (P (f i))) :=
    ((List.perm_ext_iff_of_nodup ((Finset.univ.filter _).sort_nodup (· ≤ ·))
      ((List.nodup_finRange m).filter _)).mpr fun i ↦ by simp).eq_of_pairwise'
        ((Finset.univ.filter _).pairwise_sort (· ≤ ·))
        (((List.pairwise_lt_finRange m).filter _).imp le_of_lt)
  rw [List.ofFn_eq_map, subseq_def, ← Function.comp_def f _, ← List.map_map,
    Finset.listMap_orderEmbOfFin_finRange _ rfl, hsort, filterSeq_def, List.ofFn_eq_map,
    List.filter_map]
  rfl

private lemma regFilterLt_mem_mpPIDDescendantsExact {k s lam : ℕ}
    (z : Fin (s * lam) → Fin (k * lam + 1)) (x : RegMultiPerm k lam)
    (I : Finset (Fin (profileLen (regProfile (k + s) lam)))) {a₀ : ℕ}
    (ha₀ : a₀ ≤ ((Finset.univ.image (delSID I (interleaveReg z x).1)).filter
      fun b : Fin (k + s) ↦ b.val < k).card)
    (hmem : ∀ c < a₀, c ∈ mpDelPID I (interleaveReg z x).1) :
    let v := (mpDelPID I (interleaveReg z x).1).filter (fun c ↦ decide (c < a₀))
    v ∈ mpPIDDescendantsExact (profileLen (regProfile k lam) - v.length) x.1 := by
  intro v
  let u := delSID I (interleaveReg z x).1
  let P := Finset.univ.filter
    fun i : Fin (profileLen (regProfile (k + s) lam) - I.card) ↦ mstd u i < a₀
  have hv_eq : v = List.ofFn (subseq (mstd u) P) := by
    dsimp only [v]
    rw [mpDelPID_def, ← filterSeq_def, filterSeq_eq_ofFn_subseq'']
  have hv_len : v.length = P.card := by rw [hv_eq, List.length_ofFn]
  have hIc : Iᶜ.card = profileLen (regProfile (k + s) lam) - I.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  let eN : Fin (profileLen (regProfile (k + s) lam)) ≃o Fin (k * lam + s * lam) :=
    Fin.castOrderIso (regTotalLen_eq k s lam)
  let Sdata := Finset.univ.filter fun q : Fin (k * lam + s * lam) ↦ gapWordFn z q = none
  have hSdata : Sdata.card = profileLen (regProfile k lam) := by
    rw [← count_ofFn_outer, ofFn_gapWordFn, count_none_gapWord, profileLen_regProfile]
  have hf_mem : ∀ j : Fin P.card,
      eN (Iᶜ.orderEmbOfFin hIc (P.orderEmbOfFin rfl j)) ∈ Sdata := fun j ↦ by
    have hjP : P.orderEmbOfFin rfl j ∈ P := Finset.orderEmbOfFin_mem P rfl j
    have hlt_u : (u (P.orderEmbOfFin rfl j)).val < k :=
      (mstd_lt_regDataClass_iff u _).mp (lt_of_lt_of_le (Finset.mem_filter.mp hjP).2 ha₀)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (interleaveReg_val_lt_iff z x _).mp hlt_u⟩
  obtain ⟨g, hg_emb⟩ : ∃ g : Fin P.card ↪o Fin (profileLen (regProfile k lam)),
      ∀ j : Fin P.card, Sdata.orderEmbOfFin hSdata (g j) =
        eN (Iᶜ.orderEmbOfFin hIc (P.orderEmbOfFin rfl j)) := by
    refine ⟨OrderEmbedding.ofStrictMono
      (fun j ↦ (Sdata.orderIsoOfFin hSdata).symm
        ⟨eN (Iᶜ.orderEmbOfFin hIc (P.orderEmbOfFin rfl j)), hf_mem j⟩)
      (fun a b hab ↦ (Sdata.orderIsoOfFin hSdata).symm.lt_iff_lt.mpr
        (Subtype.mk_lt_mk.mpr (eN.lt_iff_lt.mpr
          ((Iᶜ.orderEmbOfFin hIc).lt_iff_lt.mpr
            ((P.orderEmbOfFin rfl).lt_iff_lt.mpr hab))))),
      fun j ↦ mpOrderEmbOfFin_symm_apply Sdata hSdata _⟩
  have hg_val : ∀ j : Fin P.card,
      (x.1 (g j)).castAdd s = subseq u P j := fun j ↦ by
    have hsymm : (finCongr (regTotalLen_eq k s lam)).symm
        (eN (Iᶜ.orderEmbOfFin hIc (P.orderEmbOfFin rfl j))) =
        Iᶜ.orderEmbOfFin hIc (P.orderEmbOfFin rfl j) :=
      Fin.ext rfl
    have h2 := interleaveReg_data_orderEmb z x (g j)
    dsimp only at h2
    rw [mpOrderEmbOfFin_cast Sdata _ hSdata (g j) (g j) rfl, hg_emb j, hsymm] at h2
    exact h2.symm
  let K : Finset (Fin (profileLen (regProfile k lam))) := Finset.univ.map g.toEmbedding
  have hK : K.card = P.card := by simp [K]
  have hPn : P.card ≤ profileLen (regProfile k lam) :=
    hK ▸ (Finset.card_le_univ K).trans_eq (Fintype.card_fin _)
  let J : Finset (Fin (profileLen (regProfile k lam))) := Kᶜ
  have hJ : J.card = profileLen (regProfile k lam) - v.length := by
    rw [Finset.card_compl, Fintype.card_fin, hK, hv_len]
  have hJc : Jᶜ.card = profileLen (regProfile k lam) - J.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  have hlenJ : P.card = profileLen (regProfile k lam) - J.card := by omega
  have hordK : Jᶜ.orderEmbOfFin hJc =
      (Fin.castOrderIso hlenJ.symm).toOrderEmbedding.trans g := by
    symm
    exact Finset.orderEmbOfFin_unique' hJc fun i ↦ by
      rw [compl_compl]; exact Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩
  have hmstd_w : mstd (subseq (mstd u) P) = subseq (mstd u) P := by
    refine mstd_eq_self_of_forall_lt_mem (a₀ := a₀) _ (fun j ↦ ?_) (fun c hc ↦ ?_)
    · exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem P rfl j)).2
    · have hcv : c ∈ v := List.mem_filter.mpr ⟨hmem c hc, decide_eq_true hc⟩
      rw [hv_eq] at hcv
      exact List.mem_ofFn.mp hcv
  have hcast : ∀ i : Fin (profileLen (regProfile k lam) - J.card),
      (Fin.castOrderIso hlenJ.symm).toOrderEmbedding i = finCongr hlenJ.symm i := fun _ ↦ rfl
  have hcastAdd_lt : ∀ x y : Fin k, x.castAdd s < y.castAdd s ↔ x < y := fun _ _ ↦ Iff.rfl
  have hmstd_del : mstd (delSID J x.1) = subseq (mstd u) P ∘ finCongr hlenJ.symm := by
    refine (mstd_eq_of_lt_iff
        (v := subseq (mstd u) P ∘ finCongr hlenJ.symm) fun i j ↦ ?_).trans
      (funext fun i ↦ (mstd_comp_equiv (finCongr hlenJ.symm) (subseq (mstd u) P) i).trans
        (congrFun hmstd_w (finCongr hlenJ.symm i)))
    simp only [delSID_apply, hordK, Function.comp_apply, RelEmbedding.trans_apply, hcast,
      subseq_apply]
    rw [← hcastAdd_lt, hg_val, hg_val, subseq_apply, subseq_apply, ← mstd_lt_iff u]
  refine mem_mpPIDDescendantsExact_iff.mpr ⟨J, hJ, ?_⟩
  rw [mpDelPID_def, hmstd_del, hv_eq, ofFn_comp_finCongr]

private lemma regFilterLt_self_count {k s lam : ℕ}
    (z : Fin (s * lam) → Fin (k * lam + 1)) (x : RegMultiPerm k lam)
    (I : Finset (Fin (profileLen (regProfile (k + s) lam)))) :
    let u := delSID I (interleaveReg z x).1
    let a := ((Finset.univ.image u).filter fun b : Fin (k + s) ↦ b.val < k).card
    let v := (mpDelPID I (interleaveReg z x).1).filter (fun c ↦ decide (c < a))
    profileLen (regProfile k lam) - v.length ≤ I.card ∧
      (∀ c < a, c ∈ mpDelPID I (interleaveReg z x).1) := by
  intro u a v
  have hmem : ∀ c < a, c ∈ mpDelPID I (interleaveReg z x).1 := fun c hc ↦
    mem_ofFn_mstd_of_lt_card u (lt_of_lt_of_le hc (Finset.card_filter_le _ _))
  let e := finCongr (regTotalLen_eq k s lam)
  let Sdata := Finset.univ.filter fun q : Fin (k * lam + s * lam) ↦ gapWordFn z q = none
  have hSdata : Sdata.card = profileLen (regProfile k lam) := by
    rw [← count_ofFn_outer, ofFn_gapWordFn, count_none_gapWord, profileLen_regProfile]
  let D_all := Finset.univ.filter fun p : Fin (profileLen (regProfile (k + s) lam)) ↦
    ((interleaveReg z x).1 p).val < k
  have hD_all : D_all.card = profileLen (regProfile k lam) := by
    rw [← hSdata]
    refine Finset.card_bij (fun p _ ↦ e p) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
    · intro p hp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (interleaveReg_val_lt_iff z x p).mp (Finset.mem_filter.mp hp).2⟩
    · intro q hq
      have hq' : gapWordFn z (e (e.symm q)) = none := by
        rw [e.apply_symm_apply]; exact (Finset.mem_filter.mp hq).2
      exact ⟨e.symm q, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (interleaveReg_val_lt_iff z x _).mpr hq'⟩, e.apply_symm_apply q⟩
  have hIc : Iᶜ.card = profileLen (regProfile (k + s) lam) - I.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  have hv_eq : v = List.ofFn (subseq (mstd u) (Finset.univ.filter fun i ↦ mstd u i < a)) := by
    dsimp only [v]
    rw [mpDelPID_def, ← filterSeq_def, filterSeq_eq_ofFn_subseq'']
  have hv_card : v.length = (D_all.filter (· ∉ I)).card := by
    rw [hv_eq, List.length_ofFn]
    refine Finset.card_bij (fun i _ ↦ Iᶜ.orderEmbOfFin hIc i)
      (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ (Iᶜ.orderEmbOfFin hIc).injective h) ?_
    · have hp : Iᶜ.orderEmbOfFin hIc i ∈ Iᶜ := Finset.orderEmbOfFin_mem Iᶜ hIc i
      have hlt : (u i).val < k := (mstd_lt_regDataClass_iff u i).mp (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
        Finset.mem_compl.mp hp⟩
    · intro p hp
      have hpD := (Finset.mem_filter.mp hp).1
      have hpI := (Finset.mem_filter.mp hp).2
      have hpIc : p ∈ Iᶜ := Finset.mem_compl.mpr hpI
      let i := (Iᶜ.orderIsoOfFin hIc).symm ⟨p, hpIc⟩
      have hi_emb : Iᶜ.orderEmbOfFin hIc i = p := mpOrderEmbOfFin_symm_apply Iᶜ hIc ⟨p, hpIc⟩
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mstd_lt_regDataClass_iff u i).mpr ?_⟩,
        hi_emb⟩
      change ((interleaveReg z x).1 (Iᶜ.orderEmbOfFin hIc i)).val < k
      rw [hi_emb]
      exact (Finset.mem_filter.mp hpD).2
  have hpart := Finset.card_filter_add_card_filter_not (s := D_all) (p := (· ∈ I))
  have hle_I : (D_all.filter (· ∈ I)).card ≤ I.card :=
    Finset.card_le_card fun p hp ↦ (Finset.mem_filter.mp hp).2
  rw [hD_all, ← hv_card] at hpart
  exact ⟨by omega, hmem⟩

private lemma regular_common_data_pid_of_le {k s lam d : ℕ}
    {z z' : Fin (s * lam) → Fin (k * lam + 1)} {x x' : RegMultiPerm k lam}
    {I I' : Finset (Fin (profileLen (regProfile (k + s) lam)))} (hI : I.card = d) {y : List ℕ}
    (hy : mpDelPID I (interleaveReg z x).1 = y)
    (hy' : mpDelPID I' (interleaveReg z' x').1 = y)
    (hle : ((Finset.univ.image (delSID I (interleaveReg z x).1)).filter
        fun b : Fin (k + s) ↦ b.val < k).card ≤
      ((Finset.univ.image (delSID I' (interleaveReg z' x').1)).filter
        fun b : Fin (k + s) ↦ b.val < k).card) :
    ∃ δ ≤ d, ∃ v : List ℕ,
      v ∈ mpPIDDescendantsExact δ x.1 ∧ v ∈ mpPIDDescendantsExact δ x'.1 := by
  set a := ((Finset.univ.image (delSID I (interleaveReg z x).1)).filter
    fun b : Fin (k + s) ↦ b.val < k).card
  obtain ⟨hδ, hmem⟩ := regFilterLt_self_count z x I
  have hmem' : ∀ c < a, c ∈ mpDelPID I' (interleaveReg z' x').1 := fun c hc ↦
    hy'.symm ▸ hy ▸ hmem c hc
  have hx := regFilterLt_mem_mpPIDDescendantsExact z x I (le_rfl : a ≤ a) hmem
  have hx' := regFilterLt_mem_mpPIDDescendantsExact z' x' I' hle hmem'
  rw [hy] at hδ hx
  rw [hy'] at hx'
  exact ⟨profileLen (regProfile k lam) - (y.filter fun c ↦ decide (c < a)).length,
    hδ.trans_eq hI, y.filter fun c ↦ decide (c < a), hx, hx'⟩

/-- **Common Regular PID Output** (`mp:lem:regular-common-data-pid`):
if $\mathrm{Int}^{\mathrm{reg}}_z(x)$ and $\mathrm{Int}^{\mathrm{reg}}_{z'}(x')$ share a common
$d$-PID descendant $y$, then $x$ and $x'$ share a common exact-$\delta$ multipermutation PID
descendant for some $\delta \le d$. -/
theorem regular_common_data_pid {k s lam d : ℕ}
    {z z' : Fin (s * lam) → Fin (k * lam + 1)} {x x' : RegMultiPerm k lam} {y : List ℕ}
    (hx : y ∈ mpPIDDescendantsExact d (interleaveReg z x).1)
    (hx' : y ∈ mpPIDDescendantsExact d (interleaveReg z' x').1) :
    ∃ δ ≤ d, ∃ v : List ℕ,
      v ∈ mpPIDDescendantsExact δ x.1 ∧ v ∈ mpPIDDescendantsExact δ x'.1 := by
  obtain ⟨I, hI, hy⟩ := mem_mpPIDDescendantsExact_iff.mp hx
  obtain ⟨I', hI', hy'⟩ := mem_mpPIDDescendantsExact_iff.mp hx'
  rcases le_total
      (((Finset.univ.image (delSID I (interleaveReg z x).1)).filter
        fun b : Fin (k + s) ↦ b.val < k).card)
      (((Finset.univ.image (delSID I' (interleaveReg z' x').1)).filter
        fun b : Fin (k + s) ↦ b.val < k).card) with hle | hge
  · exact regular_common_data_pid_of_le hI hy hy' hle
  · obtain ⟨δ, hδ, v, hv', hv⟩ := regular_common_data_pid_of_le hI' hy' hy hge
    exact ⟨δ, hδ, v, hv, hv'⟩

/-- Up-to-$t$ form of `regular_common_data_pid` (`mp:lem:regular-common-data-pid`). -/
theorem regular_common_data_pid_le {k s lam t : ℕ}
    {z z' : Fin (s * lam) → Fin (k * lam + 1)} {x x' : RegMultiPerm k lam} {y : List ℕ}
    (hx : y ∈ mpPIDDescendantsLe t (interleaveReg z x).1)
    (hx' : y ∈ mpPIDDescendantsLe t (interleaveReg z' x').1) :
    ∃ v : List ℕ, v ∈ mpPIDDescendantsLe t x.1 ∧ v ∈ mpPIDDescendantsLe t x'.1 := by
  obtain ⟨d₁, hd₁, hx₁⟩ := mem_mpPIDDescendantsLe_iff.mp hx
  obtain ⟨d₂, hd₂, hx₂⟩ := mem_mpPIDDescendantsLe_iff.mp hx'
  have hl₁ := length_mem_mpPIDDescendantsExact hx₁
  have hl₂ := length_mem_mpPIDDescendantsExact hx₂
  have hd₁_le : d₁ ≤ profileLen (regProfile (k + s) lam) := by
    obtain ⟨I₁, hI₁, _⟩ := mem_mpPIDDescendantsExact_iff.mp hx₁
    exact hI₁ ▸ (Finset.card_le_univ I₁).trans_eq (Fintype.card_fin _)
  have hd₂_le : d₂ ≤ profileLen (regProfile (k + s) lam) := by
    obtain ⟨I₂, hI₂, _⟩ := mem_mpPIDDescendantsExact_iff.mp hx₂
    exact hI₂ ▸ (Finset.card_le_univ I₂).trans_eq (Fintype.card_fin _)
  have hd_eq : d₁ = d₂ := by omega
  subst hd_eq
  obtain ⟨δ, hδ, v, hvx, hvx'⟩ := regular_common_data_pid hx₁ hx₂
  exact ⟨v, mem_mpPIDDescendantsLe_iff.mpr ⟨δ, hδ.trans hd₁, hvx⟩,
    mem_mpPIDDescendantsLe_iff.mpr ⟨δ, hδ.trans hd₁, hvx'⟩⟩

/-! ### 2. Regular Parameters and $\lambda = 1$ Permutation Bridge (§5.6) -/

/-- Vanishing-class count $\eta_{\lambda,t} = \lfloor t / \lambda \rfloor$ for $\lambda$-regular
profiles (`mp:subsec:regular`). -/
def regEta (lam t : ℕ) : ℕ := t / lam

lemma regEta_def (lam t : ℕ) : regEta lam t = t / lam := by rfl

lemma regEta_eq_zero_of_lt {lam t : ℕ} (h : t < lam) : regEta lam t = 0 := by
  rw [regEta_def]; exact Nat.div_eq_of_lt h

lemma maxVanishCard_regProfile_le {k lam : ℕ} (hlam : 1 ≤ lam) (t : ℕ) :
    maxVanishCard (regProfile k lam) t ≤ regEta lam t := by
  rw [maxVanishCard_def, regEta_def]
  refine Finset.sup_le fun A hA ↦ ?_
  have hsum := mem_vanishSets_iff.mp hA
  have hmul : A.card * lam ≤ t := by
    simpa [regProfile_apply] using hsum
  exact (Nat.le_div_iff_mul_le hlam).mpr hmul

theorem maxVanishCard_regProfile_eq {k lam t : ℕ} (hlam : 1 ≤ lam) (hk : regEta lam t ≤ k) :
    maxVanishCard (regProfile k lam) t = regEta lam t := by
  refine le_antisymm (maxVanishCard_regProfile_le hlam t) ?_
  let A : Finset (Fin k) := Finset.univ.filter fun a : Fin k ↦ a.val < regEta lam t
  have hAc : A.card = regEta lam t := card_fin_filter_lt hk
  have hA : A ∈ vanishSets (regProfile k lam) t := by
    rw [mem_vanishSets_iff]
    simp_rw [regProfile_apply]
    rw [Finset.sum_const, smul_eq_mul, hAc, regEta_def]
    exact Nat.div_mul_le_self t lam
  exact hAc ▸ Finset.le_sup (f := Finset.card) hA

lemma hasSingletonClass_regProfile_eq_zero {k lam : ℕ} (hlam : 2 ≤ lam) :
    hasSingletonClass (regProfile k lam) = 0 :=
  (hasSingletonClass_eq_zero_iff (regProfile k lam)).mpr fun a ↦ by
    rw [regProfile_apply]; omega

/-- Number of added symbol classes $s_{\mathrm{SID}}^{\mathrm{reg}}(\lambda, t)$
(`mp:subsec:regular`). -/
def regSIDBlocks (lam t : ℕ) : ℕ :=
  if lam = 1 then 4 * t else (5 * t + lam - 1) / lam

/-- Total added redundancy symbols $R_{\mathrm{SID}}^{\mathrm{reg}}(\lambda, t)$
(`mp:subsec:regular`). -/
def regSIDRedundancy (lam t : ℕ) : ℕ :=
  lam * regSIDBlocks lam t

lemma regSIDBlocks_def (lam t : ℕ) :
    regSIDBlocks lam t = if lam = 1 then 4 * t else (5 * t + lam - 1) / lam := by rfl

lemma regSIDBlocks_one (t : ℕ) : regSIDBlocks 1 t = 4 * t := by simp [regSIDBlocks_def]

lemma regSIDRedundancy_def (lam t : ℕ) :
    regSIDRedundancy lam t = lam * regSIDBlocks lam t := by rfl

lemma regSIDRedundancy_one (t : ℕ) : regSIDRedundancy 1 t = 4 * t := by
  rw [regSIDRedundancy_def, regSIDBlocks_one, one_mul]

lemma regSIDRedundancy_of_two_le {lam : ℕ} (hlam : 2 ≤ lam) (t : ℕ) :
    regSIDRedundancy lam t = lam * ((5 * t + lam - 1) / lam) := by
  rw [regSIDRedundancy_def, regSIDBlocks_def]
  simp only [show lam ≠ 1 by omega, ↓reduceIte]

private lemma le_mul_ceil_div {a lam : ℕ} (hlam : 1 ≤ lam) :
    a ≤ lam * ((a + lam - 1) / lam) := by
  have hm := Nat.div_add_mod (a + lam - 1) lam
  have hmod : (a + lam - 1) % lam ≤ lam - 1 :=
    Nat.le_pred_of_lt (Nat.mod_lt _ hlam)
  omega

lemma five_mul_le_regSIDRedundancy {lam : ℕ} (hlam : 2 ≤ lam) (t : ℕ) :
    5 * t ≤ regSIDRedundancy lam t := by
  rw [regSIDRedundancy_of_two_le hlam]
  exact le_mul_ceil_div (by omega)

/-- Number of added symbol classes $s_{\mathrm{PID}}^{\mathrm{reg}}(\lambda, t)$
(`mp:subsec:regular`). -/
def regPIDBlocks (lam t : ℕ) : ℕ :=
  if lam = 1 then 7 * t - 1
  else if t < lam then regSIDBlocks lam t
  else (5 * t + 2 * regEta lam t + lam - 1) / lam

/-- Total added redundancy symbols $R_{\mathrm{PID}}^{\mathrm{reg}}(\lambda, t)$
(`mp:subsec:regular`). -/
def regPIDRedundancy (lam t : ℕ) : ℕ :=
  lam * regPIDBlocks lam t

lemma regPIDBlocks_def (lam t : ℕ) :
    regPIDBlocks lam t =
      if lam = 1 then 7 * t - 1
      else if t < lam then regSIDBlocks lam t
      else (5 * t + 2 * regEta lam t + lam - 1) / lam := by rfl

lemma regPIDBlocks_one (t : ℕ) : regPIDBlocks 1 t = 7 * t - 1 := by simp [regPIDBlocks_def]

lemma regPIDBlocks_of_lt {lam t : ℕ} (h1 : lam ≠ 1) (htl : t < lam) :
    regPIDBlocks lam t = regSIDBlocks lam t := by
  rw [regPIDBlocks_def]
  simp only [h1, ↓reduceIte, htl]

theorem regPIDBlocks_eq (lam t : ℕ) :
    regPIDBlocks lam t =
      if lam = 1 then 7 * t - 1 else (5 * t + 2 * regEta lam t + lam - 1) / lam := by
  rw [regPIDBlocks_def]
  by_cases h1 : lam = 1
  · simp [h1]
  · by_cases htl : t < lam
    · simp [h1, htl, regSIDBlocks_def, regEta_eq_zero_of_lt htl]
    · simp [h1, htl]

lemma regPIDRedundancy_def (lam t : ℕ) :
    regPIDRedundancy lam t = lam * regPIDBlocks lam t := by rfl

lemma regPIDRedundancy_one (t : ℕ) : regPIDRedundancy 1 t = 7 * t - 1 := by
  rw [regPIDRedundancy_def, regPIDBlocks_one, one_mul]

theorem regPIDRedundancy_eq (lam t : ℕ) :
    regPIDRedundancy lam t =
      if lam = 1 then 7 * t - 1
      else lam * ((5 * t + 2 * regEta lam t + lam - 1) / lam) := by
  rw [regPIDRedundancy_def, regPIDBlocks_eq]
  by_cases h1 : lam = 1
  · simp [h1]
  · simp only [h1, ↓reduceIte]

theorem regPIDRedundancy_eq_regSIDRedundancy_of_lt {lam t : ℕ} (ht : 1 ≤ t) (h : t < lam) :
    regPIDRedundancy lam t = regSIDRedundancy lam t := by
  rw [regPIDRedundancy_def, regSIDRedundancy_def, regPIDBlocks_of_lt (by omega) h]

lemma five_mul_add_two_eta_le_regPIDRedundancy {lam : ℕ} (hlam : 2 ≤ lam) (t : ℕ) :
    5 * t + 2 * regEta lam t ≤ regPIDRedundancy lam t := by
  rw [regPIDRedundancy_eq]
  simp only [show lam ≠ 1 by omega, ↓reduceIte]
  exact le_mul_ceil_div (by omega)

/-- Cast a strictly regular multipermutation along alphabet-size and multiplicity equalities. -/
def regCast {k₁ k₂ lam₁ lam₂ : ℕ} (hk : k₁ = k₂) (hl : lam₁ = lam₂)
    (x : RegMultiPerm k₁ lam₁) : RegMultiPerm k₂ lam₂ :=
  ⟨fun i ↦ finCongr hk
      (x.1 (finCongr (by rw [profileLen_regProfile, profileLen_regProfile, hk, hl]) i)),
   fun a ↦ by subst hk hl; exact x.2 a⟩

@[simp]
lemma regCast_rfl {k lam : ℕ} (x : RegMultiPerm k lam) : regCast rfl rfl x = x := by rfl

@[simp]
lemma regCast_apply {k₁ k₂ lam₁ lam₂ : ℕ} (hk : k₁ = k₂) (hl : lam₁ = lam₂)
    (x : RegMultiPerm k₁ lam₁) (i : Fin (profileLen (regProfile k₂ lam₂))) :
    (regCast hk hl x).1 i =
      finCongr hk
        (x.1 (finCongr (by rw [profileLen_regProfile, profileLen_regProfile, hk, hl]) i)) := by
  rfl

lemma regCast_symm_left {k₁ k₂ lam₁ lam₂ : ℕ} (hk : k₁ = k₂) (hl : lam₁ = lam₂)
    (x : RegMultiPerm k₁ lam₁) : regCast hk.symm hl.symm (regCast hk hl x) = x := by
  subst hk hl; rfl

lemma regCast_symm_right {k₁ k₂ lam₁ lam₂ : ℕ} (hk : k₁ = k₂) (hl : lam₁ = lam₂)
    (y : RegMultiPerm k₂ lam₂) : regCast hk hl (regCast hk.symm hl.symm y) = y := by
  subst hk hl; rfl

private lemma regOneLen_eq (k : ℕ) : profileLen (regProfile k 1) = k := by
  rw [profileLen_regProfile, mul_one]

/-- Canonical equivalence $\mathcal{M}_{k, 1} \simeq \mathcal{S}_k$. -/
noncomputable def regOnePermEquiv (k : ℕ) : RegMultiPerm k 1 ≃ Equiv.Perm (Fin k) where
  toFun x :=
    let e := finCongr (regOneLen_eq k)
    let f : Fin k → Fin k := fun i ↦ x.1 (e.symm i)
    have hf : Function.Injective f := fun i j hij ↦ by
      have hcnt : (Finset.univ.filter fun p : Fin (profileLen (regProfile k 1)) ↦
          x.1 p = f i).card = 1 := by
        rw [← symCount_def, x.2 (f i), regProfile_apply]
      have hi_mem : e.symm i ∈ Finset.univ.filter fun p ↦ x.1 p = f i :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hj_mem : e.symm j ∈ Finset.univ.filter fun p ↦ x.1 p = f i :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.symm⟩
      exact e.symm.injective (Finset.card_le_one.mp hcnt.le _ hi_mem _ hj_mem)
    Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  invFun μ :=
    let e := finCongr (regOneLen_eq k)
    ⟨fun p ↦ μ (e p), fun a ↦ by
      rw [regProfile_apply, symCount_def]
      have hset : (Finset.univ.filter fun p : Fin (profileLen (regProfile k 1)) ↦
          μ (e p) = a) = {e.symm (μ.symm a)} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hp ↦ e.injective (by
            rw [e.apply_symm_apply]
            exact (μ.symm_apply_eq.mpr hp.symm).symm),
          fun hp ↦ by rw [hp, e.apply_symm_apply, μ.apply_symm_apply]⟩
      rw [hset, Finset.card_singleton]⟩
  left_inv x := Subtype.ext <| funext fun p ↦ by
    change x.1 ((finCongr (regOneLen_eq k)).symm (finCongr (regOneLen_eq k) p)) = x.1 p
    rw [(finCongr (regOneLen_eq k)).symm_apply_apply]
  right_inv μ := Equiv.ext fun i ↦ by
    change μ (finCongr (regOneLen_eq k) ((finCongr (regOneLen_eq k)).symm i)) = μ i
    rw [(finCongr (regOneLen_eq k)).apply_symm_apply]

lemma ofFn_regOnePermEquiv (k : ℕ) (x : RegMultiPerm k 1) :
    List.ofFn (regOnePermEquiv k x) = List.ofFn x.1 := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp only [List.getElem_ofFn]
  rfl

lemma ofFn_regOnePermEquiv_symm (k : ℕ) (μ : Equiv.Perm (Fin k)) :
    List.ofFn ((regOnePermEquiv k).symm μ).1 = List.ofFn μ := by
  have h := ofFn_regOnePermEquiv k ((regOnePermEquiv k).symm μ)
  rw [(regOnePermEquiv k).apply_symm_apply] at h
  exact h.symm

lemma filterSeq_regOnePermEquiv_cast {k s₁ s₂ lam : ℕ} (hs : s₁ = s₂) (h1 : lam = 1)
    {enc : Equiv.Perm (Fin k) → Equiv.Perm (Fin (k + s₁))} (henc : IsFullSystematic enc)
    (x : RegMultiPerm k lam) :
    filterSeq (regCast (congrArg (k + ·) hs) h1.symm
        ((regOnePermEquiv (k + s₁)).symm (enc (regOnePermEquiv k (regCast rfl h1 x))))).1
        (fun a : Fin (k + s₂) ↦ a.val < k) =
      (List.ofFn x.1).map (Fin.castAdd s₂) := by
  subst hs h1
  simp only [regCast_rfl]
  have hlist : List.ofFn ((regOnePermEquiv (k + s₁)).symm (enc (regOnePermEquiv k x))).1 =
      List.ofFn (enc (regOnePermEquiv k x)) := ofFn_regOnePermEquiv_symm (k + s₁) _
  have hfs := henc.2 (regOnePermEquiv k x)
  rw [filterSeq_def, hlist, ← filterSeq_def, hfs, ofFn_regOnePermEquiv]

private lemma delSIDList_comp_finCongr' {α : Type*} {a b : ℕ} (h : a = b)
    (I : Finset (Fin a)) (f : Fin b → α) :
    delSIDList I (f ∘ finCongr h) = delSIDList (I.map (finCongr h).toEmbedding) f := by
  subst h
  have hid : (finCongr (rfl : a = a)).toEmbedding = Function.Embedding.refl (Fin a) := rfl
  rw [hid, Finset.map_refl]
  rfl

lemma mpSIDDescendantsLe_regCast_iff {k₁ k₂ lam₁ lam₂ t : ℕ} (hk : k₁ = k₂)
    (hl : lam₁ = lam₂) (c : RegMultiPerm k₁ lam₁) (y : List (Fin k₂)) :
    y ∈ mpSIDDescendantsLe t (regCast hk hl c).1 ↔
      y.map (finCongr hk.symm) ∈ mpSIDDescendantsLe t c.1 := by
  subst hk hl; simp [regCast_rfl]

lemma mpSIDDescendantsLe_regOnePermEquiv_symm_iff {m t : ℕ} (μ : Equiv.Perm (Fin m))
    (y : List (Fin m)) :
    y ∈ mpSIDDescendantsLe t ((regOnePermEquiv m).symm μ).1 ↔ y ∈ sidDescendantsLe t μ := by
  have hfun : ((regOnePermEquiv m).symm μ).1 = μ ∘ finCongr (regOneLen_eq m) := rfl
  rw [mem_mpSIDDescendantsLe_iff, mem_sidDescendantsLe_iff]
  constructor
  · rintro ⟨d, hd, hyd⟩
    obtain ⟨I, hI, rfl⟩ := mem_mpSIDDescendantsExact_iff.mp hyd
    refine ⟨I.map (finCongr (regOneLen_eq m)).toEmbedding,
      by rw [Finset.card_map, hI]; exact hd, ?_⟩
    rw [mpDelSID_def, hfun, delSIDList_comp_finCongr']
  · rintro ⟨I, hI, rfl⟩
    refine ⟨I.card, hI, mem_mpSIDDescendantsExact_iff.mpr
      ⟨I.map (finCongr (regOneLen_eq m)).symm.toEmbedding, Finset.card_map _, ?_⟩⟩
    rw [mpDelSID_def, hfun, delSIDList_comp_finCongr']
    congr 1; ext a; simp

lemma mpPIDDescendantsLe_regCast_iff {k₁ k₂ lam₁ lam₂ t : ℕ} (hk : k₁ = k₂)
    (hl : lam₁ = lam₂) (c : RegMultiPerm k₁ lam₁) (y : List ℕ) :
    y ∈ mpPIDDescendantsLe t (regCast hk hl c).1 ↔ y ∈ mpPIDDescendantsLe t c.1 := by
  subst hk hl; rfl

lemma mpPIDDescendantsLe_regOnePermEquiv_symm_to_perm {m t : ℕ}
    (μ : Equiv.Perm (Fin m)) {y : List ℕ}
    (hy : y ∈ mpPIDDescendantsLe t ((regOnePermEquiv m).symm μ).1) :
    y.length ≤ m ∧
      ∃ (hdy : y.length = m - (m - y.length)),
        m - y.length ≤ t ∧
          (finCongr hdy).permCongr y.stdPerm ∈ pidDescendantsExact (m - y.length) μ := by
  have hfun : ((regOnePermEquiv m).symm μ).1 = μ ∘ finCongr (regOneLen_eq m) := rfl
  obtain ⟨d, hd, hyd⟩ := mem_mpPIDDescendantsLe_iff.mp hy
  obtain ⟨I, hI, rfl⟩ := mem_mpPIDDescendantsExact_iff.mp hyd
  have hlen_m : profileLen (regProfile m 1) = m := regOneLen_eq m
  have hd_le : d ≤ m := by
    have := (Finset.card_le_univ I).trans_eq (Fintype.card_fin _)
    omega
  have hlen_y : (mpDelPID I ((regOnePermEquiv m).symm μ).1).length = m - d := by
    have h1 := length_mpDelPID I ((regOnePermEquiv m).symm μ).1
    omega
  have hIc : Iᶜ.card = profileLen (regProfile m 1) - I.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  let I' : Finset (Fin m) := I.map (finCongr (regOneLen_eq m)).toEmbedding
  have hI' : I'.card = d := by rw [Finset.card_map, hI]
  have hI'c : I'ᶜ.card = m - I'.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hdel_len : profileLen (regProfile m 1) - I.card = m - I'.card := by omega
  have hord : ∀ i : Fin (profileLen (regProfile m 1) - I.card),
      finCongr (regOneLen_eq m) (Iᶜ.orderEmbOfFin hIc i) =
        I'ᶜ.orderEmbOfFin hI'c (finCongr hdel_len i) := fun i ↦ by
    have h1 : (Fin.castOrderIso hdel_len).symm.toOrderEmbedding.trans
        ((Iᶜ.orderEmbOfFin hIc).trans
          (Fin.castOrderIso (regOneLen_eq m)).toOrderEmbedding) =
        I'ᶜ.orderEmbOfFin hI'c := by
      refine Finset.orderEmbOfFin_unique' hI'c fun j ↦ ?_
      have hj := Finset.mem_compl.mp
        (Finset.orderEmbOfFin_mem Iᶜ hIc ((Fin.castOrderIso hdel_len).symm j))
      refine Finset.mem_compl.mpr fun hm ↦ ?_
      rcases Finset.mem_map.mp hm with ⟨q, hq, hqe⟩
      exact hj ((finCongr (regOneLen_eq m)).injective hqe ▸ hq)
    have h2 := congrArg (fun f : Fin (m - I'.card) ↪o Fin m ↦ f (finCongr hdel_len i)) h1
    simpa using h2
  have hmstd_eq : ∀ i,
      mstd (delSID I ((regOnePermEquiv m).symm μ).1) i =
        (delPID I' μ (finCongr hdel_len i)).val := fun i ↦ by
    have hinj : Function.Injective (delSID I' μ) := delSID_injective I' μ.injective
    have hm_inj : Function.Injective (delSID I ((regOnePermEquiv m).symm μ).1) :=
      fun a b h ↦ by
        simp only [delSID_apply, hfun, Function.comp_apply, hord] at h
        exact (finCongr hdel_len).injective (hinj h)
    have hm1 : (Finset.univ.image (delSID I ((regOnePermEquiv m).symm μ).1)).filter
        (· < delSID I ((regOnePermEquiv m).symm μ).1 i) =
        (Finset.univ.filter fun j ↦
          delSID I ((regOnePermEquiv m).symm μ).1 j <
            delSID I ((regOnePermEquiv m).symm μ).1 i).image
          (delSID I ((regOnePermEquiv m).symm μ).1) := by
      ext c; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨j, hjc⟩, hclt⟩ ↦ ⟨j, hjc.symm ▸ hclt, hjc⟩,
        fun ⟨j, hjlt, hjc⟩ ↦ ⟨⟨j, hjc⟩, hjc ▸ hjlt⟩⟩
    rw [mstd_apply, hm1, Finset.card_image_of_injective _ hm_inj, delPID_def,
      std_val_eq_card_lt hinj]
    refine Finset.card_bij (fun j _ ↦ finCongr hdel_len j)
      (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ (finCongr hdel_len).injective h)
      (fun j hj ↦ ⟨(finCongr hdel_len).symm j, ?_, by simp⟩)
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hj' := (Finset.mem_filter.mp hj).2
      simpa only [delSID_apply, hfun, Function.comp_apply, hord] using hj'
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hj' := (Finset.mem_filter.mp hj).2
      simpa only [delSID_apply, hfun, Function.comp_apply, hord, Equiv.apply_symm_apply] using hj'
  let τ : Equiv.Perm (Fin (m - I'.card)) := delPID I' μ
  have hI'd : I'.card = m - (mpDelPID I ((regOnePermEquiv m).symm μ).1).length := by omega
  refine ⟨by omega, by omega, by omega, mem_pidDescendantsExact_iff.mpr ⟨I', hI'd, ?_⟩⟩
  have hdy : (mpDelPID I ((regOnePermEquiv m).symm μ).1).length =
      m - (m - (mpDelPID I ((regOnePermEquiv m).symm μ).1).length) := by omega
  let π₁ := (finCongr hdy).permCongr (mpDelPID I ((regOnePermEquiv m).symm μ).1).stdPerm
  let π₂ := (finCongr (congrArg (m - ·) hI'd)).permCongr τ
  have hget : ∀ a : Fin (m - (m - (mpDelPID I ((regOnePermEquiv m).symm μ).1).length)),
      (mpDelPID I ((regOnePermEquiv m).symm μ).1).get ((finCongr hdy).symm a) =
        (π₂ a).val := fun a ↦ by
    simp only [mpDelPID_def, List.get_eq_getElem, List.getElem_ofFn, hmstd_eq]
    rfl
  have hlt : ∀ a b, π₁ a < π₁ b ↔ π₂ a < π₂ b := fun a b ↦ by
    change (mpDelPID I ((regOnePermEquiv m).symm μ).1).stdPerm ((finCongr hdy).symm a) <
      (mpDelPID I ((regOnePermEquiv m).symm μ).1).stdPerm ((finCongr hdy).symm b) ↔ _
    rw [List.stdPerm_lt_iff]
    have hlt_symm : (finCongr hdy).symm a < (finCongr hdy).symm b ↔ a < b := Iff.rfl
    rw [hget a, hget b, hlt_symm]
    constructor
    · rintro (h | ⟨heq, hlt_ab⟩)
      · exact h
      · exact absurd (Fin.ext heq) (π₂.injective.ne (ne_of_lt hlt_ab))
    · intro h
      exact Or.inl h
  have heq_std : π₁ = π₂ :=
    (eq_std_of_lt_iff (π := π₁) π₂.injective hlt).trans (std_perm π₂)
  exact heq_std.symm

/-! ### 3. Channel Coincidence for $\lambda > t$ (§5.6) -/

/-- **Channel Coincidence (Word Level)** (`mp:thm:strict-regular`): if $\lambda > t$ and
$|I| \le t$, every symbol class still has at least $\lambda - t \ge 1$ surviving occurrences,
so tie-preserving standardization collapses to the identity map `Fin.val`. -/
theorem strictRegChannel_mpDelPID_eq_map {m lam t : ℕ} (h : t < lam)
    {I : Finset (Fin (profileLen (regProfile m lam)))} (hI : I.card ≤ t)
    (c : RegMultiPerm m lam) :
    mpDelPID I c.1 = (mpDelSID I c.1).map Fin.val := by
  have himg : Finset.univ.image (delSID I c.1) = Finset.univ := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    have hcnt := count_mpDelSID_add I c.1 a
    have hle : (I.filter fun i ↦ c.1 i = a).card ≤ t := (Finset.card_filter_le I _).trans hI
    have hma : symCount c.1 a = lam := (c.2 a).trans (regProfile_apply m lam a)
    have hpos : 0 < (mpDelSID I c.1).count a := by omega
    exact List.mem_ofFn.mp
      (by simpa [mpDelSID_def, delSIDList_def] using List.count_pos_iff.mp hpos)
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  have hi' : i < profileLen (regProfile m lam) - I.card := by simpa using hi₁
  simp only [mpDelPID_def, mpDelSID_def, delSIDList_def, List.getElem_ofFn, List.getElem_map,
    mstd_apply, himg]
  have hflt : (Finset.univ.filter fun b : Fin m ↦ b < delSID I c.1 ⟨i, hi'⟩) =
      Finset.Iio (delSID I c.1 ⟨i, hi'⟩) := by
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
  rw [hflt, Fin.card_Iio]

/-- **Channel Coincidence (Ball Level)**: for $\lambda > t$, the up-to-$t$ PID descendant ball of
$c \in \mathcal{M}_{m,\lambda}$ coincides with the `Fin.val`-image of its SID descendant ball. -/
theorem strictRegChannel_pidDescendantsLe_eq_image {m lam t : ℕ} (h : t < lam)
    (c : RegMultiPerm m lam) :
    mpPIDDescendantsLe t c.1 = (mpSIDDescendantsLe t c.1).image (List.map Fin.val) := by
  ext y
  simp only [mem_mpPIDDescendantsLe_iff, Finset.mem_image, mem_mpSIDDescendantsLe_iff]
  constructor
  · rintro ⟨d, hd, hyd⟩
    obtain ⟨I, hI, rfl⟩ := mem_mpPIDDescendantsExact_iff.mp hyd
    exact ⟨mpDelSID I c.1, ⟨d, hd, mem_mpSIDDescendantsExact_iff.mpr ⟨I, hI, rfl⟩⟩,
      (strictRegChannel_mpDelPID_eq_map h (hI ▸ hd) c).symm⟩
  · rintro ⟨ys, ⟨d, hd, hys⟩, rfl⟩
    obtain ⟨I, hI, rfl⟩ := mem_mpSIDDescendantsExact_iff.mp hys
    exact ⟨d, hd, mem_mpPIDDescendantsExact_iff.mpr
      ⟨I, hI, strictRegChannel_mpDelPID_eq_map h (hI ▸ hd) c⟩⟩

/-- **Channel Coincidence (Code Level)** (`mp:thm:strict-regular`): for $\lambda > t$, a strictly
$\lambda$-regular code corrects $t$ PIDs iff it corrects $t$ SIDs. -/
theorem strictRegChannel_isMPPIDCode_iff_isMPSIDCode {m lam t : ℕ} (h : t < lam)
    (C : Finset (RegMultiPerm m lam)) :
    IsMPPIDCode (regProfile m lam) t C ↔ IsMPSIDCode (regProfile m lam) t C := by
  constructor
  · intro hpid c₁ hc₁ c₂ hc₂ hne
    rw [Finset.disjoint_left]
    intro ys hy₁ hy₂
    have hdisj := hpid hc₁ hc₂ hne
    dsimp only at hdisj
    rw [Finset.disjoint_left] at hdisj
    have h1 : ys.map Fin.val ∈ mpPIDDescendantsLe t c₁.1 := by
      rw [strictRegChannel_pidDescendantsLe_eq_image h]
      exact Finset.mem_image.mpr ⟨ys, hy₁, rfl⟩
    have h2 : ys.map Fin.val ∈ mpPIDDescendantsLe t c₂.1 := by
      rw [strictRegChannel_pidDescendantsLe_eq_image h]
      exact Finset.mem_image.mpr ⟨ys, hy₂, rfl⟩
    exact hdisj h1 h2
  · intro hsid c₁ hc₁ c₂ hc₂ hne
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    rw [strictRegChannel_pidDescendantsLe_eq_image h] at hy₁ hy₂
    obtain ⟨ys₁, hy₁', hy₁eq⟩ := Finset.mem_image.mp hy₁
    obtain ⟨ys₂, hy₂', hy₂eq⟩ := Finset.mem_image.mp hy₂
    have hys : ys₁ = ys₂ :=
      List.map_injective_iff.mpr Fin.val_injective (hy₁eq.trans hy₂eq.symm)
    have hdisj := hsid hc₁ hc₂ hne
    dsimp only at hdisj
    rw [Finset.disjoint_left] at hdisj
    exact hdisj hy₁' (hys ▸ hy₂')

end Papers.arxiv_2609_37578

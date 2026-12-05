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
public import Papers.arxiv_2609_37578.OuterCode
public import Papers.arxiv_2609_37578.SystematicSID
public import Papers.arxiv_2609_37578.MultipermBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multipermutation Interleaving and Outer Channel Compatibility

Formalizes the interleaving, redundancy, outer-channel compatibility, and common PID data
subsequence lemmas of Section 5.5 (`General Fixed-Composition Full-Systematic Construction`) of
*Order-Optimal Systematic Permutation Codes for Correcting $t$ Deletions* (`arXiv:2609.37578v1`).

## Main declarations

- Augmented profiles, interleaving, systematicity, and redundancy: `augmentProfile`,
  `profileLen_augmentProfile`, `card_multiPerm_augmentProfile_mul`, `interleaveMPFun`,
  `interleaveMP`, `IsMPFullSystematic`, `filterSeq_interleaveMP`, `isMPFullSystematic_interleaveMP`,
  `mpCodeRedundancy`, `mpEncoderRedundancy`, `mpEncoderRedundancy_eq_encoderRedundancy`,
  `mpCodeRedundancy_image_eq_encoderRedundancy`.
- Compatibility with the projected outer channel (`mp:lem:outer-compatibility`):
  `mpToStableOuter`, `mpToStableOuter_mpDelSID_interleaveMP`,
  `sidOuterProject_mpToStableOuter_mem`, `mpExtractDataSID`,
  `mpExtractDataSID_mpDelSID_interleaveMP`, `mpExtractDataSID_mem_mpSIDDescendantsLe`,
  `stableLift_interleaveMP`, `thetaProj_stdPerm_mem_projectedOuterSet`,
  `thetaProj_stdPerm_mem_projectedOuterSet_of_le`, `outerDictLookup_mpSID_eq_some`,
  `outerDictLookup_mpPID_eq_some`.
- Common PID data-subsequence reduction (`mp:lem:common-data-pid`): `mp_common_data_pid`,
  `mp_common_data_pid_le`.

## Source correspondence

- `main_paper/multipermutation.tex` (`mp:subsec:systematic`, `mp:lem:outer-compatibility`,
  `mp:lem:common-data-pid`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_37578

/-! ### 1. Augmented Profile, Multipermutation Interleaving, and Redundancy -/

/-- Augmented composition profile $\boldsymbol m^{+r} = (m_1, \dots, m_k, 1, \dots, 1)$ obtained by
appending `r` singleton marker symbol classes (`mp:subsec:systematic`). -/
def augmentProfile {k : ℕ} (m : Fin k → ℕ) (r : ℕ) : Fin (k + r) → ℕ :=
  fun a ↦ if h : a.val < k then m ⟨a.val, h⟩ else 1

lemma augmentProfile_def {k : ℕ} (m : Fin k → ℕ) (r : ℕ) :
    augmentProfile m r = fun a ↦ if h : a.val < k then m ⟨a.val, h⟩ else 1 := by rfl

@[simp]
lemma augmentProfile_apply {k : ℕ} (m : Fin k → ℕ) (r : ℕ) (a : Fin (k + r)) :
    augmentProfile m r a = if h : a.val < k then m ⟨a.val, h⟩ else 1 := by rfl

lemma augmentProfile_castAdd {k : ℕ} (m : Fin k → ℕ) (r : ℕ) (a : Fin k) :
    augmentProfile m r (a.castAdd r) = m a := by simp

lemma augmentProfile_natAdd {k : ℕ} (m : Fin k → ℕ) (r : ℕ) (j : Fin r) :
    augmentProfile m r (Fin.natAdd k j) = 1 := by simp

lemma augmentProfile_pos {k : ℕ} {m : Fin k → ℕ} (hm : ∀ a : Fin k, 1 ≤ m a) (r : ℕ)
    (a : Fin (k + r)) : 1 ≤ augmentProfile m r a := by
  rw [augmentProfile_apply]; split_ifs with h
  · exact hm ⟨a.val, h⟩
  · exact le_rfl

/-- Appending `r` singleton marker classes increases total profile length by `r`. -/
@[simp]
theorem profileLen_augmentProfile {k : ℕ} (m : Fin k → ℕ) (r : ℕ) :
    profileLen (augmentProfile m r) = profileLen m + r := by
  change ∑ a : Fin (k + r), augmentProfile m r a = ∑ a : Fin k, m a + r
  rw [Fin.sum_univ_add]; simp

private lemma prod_factorial_augmentProfile {k : ℕ} (m : Fin k → ℕ) (r : ℕ) :
    ∏ a : Fin (k + r), (augmentProfile m r a).factorial = ∏ a : Fin k, (m a).factorial := by
  rw [Fin.prod_univ_add]; simp

/-- Exact cardinality ratio relation $|\mathcal{M}(\boldsymbol m^{+r})| \cdot n! =
|\mathcal{M}(\boldsymbol m)| \cdot (n + r)!$. -/
theorem card_multiPerm_augmentProfile_mul {k : ℕ} (m : Fin k → ℕ) (r : ℕ) :
    Fintype.card (MultiPerm (augmentProfile m r)) * (profileLen m).factorial =
      Fintype.card (MultiPerm m) * (profileLen m + r).factorial := by
  let P := ∏ a : Fin k, (m a).factorial
  have hP : 0 < P := Finset.prod_pos fun a _ ↦ Nat.factorial_pos (m a)
  refine Nat.eq_of_mul_eq_mul_right hP ?_
  calc Fintype.card (MultiPerm (augmentProfile m r)) * (profileLen m).factorial * P
      = (Fintype.card (MultiPerm (augmentProfile m r)) *
          ∏ a : Fin (k + r), (augmentProfile m r a).factorial) * (profileLen m).factorial := by
        rw [prod_factorial_augmentProfile]; ring
    _ = (profileLen (augmentProfile m r)).factorial * (profileLen m).factorial := by
        rw [card_multiPerm (augmentProfile m r)]
    _ = (Fintype.card (MultiPerm m) * P) * (profileLen m + r).factorial := by
        rw [profileLen_augmentProfile, card_multiPerm m, mul_comm]
    _ = Fintype.card (MultiPerm m) * (profileLen m + r).factorial * P := by ring

/-- Underlying sequence of $\mathrm{Int}^{\boldsymbol m}_z(x)$: replaces the $i$-th `none` ($D$) in
$W_n(z)$ with $x_i$ and marker `some j` with $k + j$ (`mp:subsec:systematic`). -/
def interleaveMPFun {k r : ℕ} {m : Fin k → ℕ} (z : Fin r → Fin (profileLen m + 1))
    (x : MultiPerm m) (p : Fin (profileLen (augmentProfile m r))) : Fin (k + r) :=
  let p₀ : Fin (profileLen m + r) := finCongr (profileLen_augmentProfile m r) p
  match hw : gapWordFn z p₀ with
  | none =>
    (x.1 ⟨((gapWord (profileLen m) r z).take p₀.val).count none,
      count_none_take_lt_of_eq_none z hw⟩).castAdd r
  | some j => ⟨k + j, by have := gapWordFn_some_lt z hw; omega⟩

lemma interleaveMPFun_of_none {k r : ℕ} {m : Fin k → ℕ} (z : Fin r → Fin (profileLen m + 1))
    (x : MultiPerm m) {p : Fin (profileLen (augmentProfile m r))}
    (hw : gapWordFn z (finCongr (profileLen_augmentProfile m r) p) = none) :
    interleaveMPFun z x p =
      (x.1 ⟨((gapWord (profileLen m) r z).take p.val).count none,
        count_none_take_lt_of_eq_none z hw⟩).castAdd r := by
  unfold interleaveMPFun; dsimp only; split
  · rfl
  · rename_i h; rw [hw] at h; cases h

lemma interleaveMPFun_of_some {k r : ℕ} {m : Fin k → ℕ} (z : Fin r → Fin (profileLen m + 1))
    (x : MultiPerm m) {p : Fin (profileLen (augmentProfile m r))} {j : ℕ}
    (hw : gapWordFn z (finCongr (profileLen_augmentProfile m r) p) = some j) :
    interleaveMPFun z x p = ⟨k + j, by have := gapWordFn_some_lt z hw; omega⟩ := by
  unfold interleaveMPFun; dsimp only; split
  · rename_i h; rw [hw] at h; cases h
  · rename_i j' h; rw [hw] at h; cases Option.some.inj h; rfl

lemma interleaveMPFun_lt_iff {k r : ℕ} {m : Fin k → ℕ} (z : Fin r → Fin (profileLen m + 1))
    (x : MultiPerm m) (p : Fin (profileLen (augmentProfile m r))) :
    (interleaveMPFun z x p).val < k ↔
      gapWordFn z (finCongr (profileLen_augmentProfile m r) p) = none := by
  cases hw : gapWordFn z (finCongr (profileLen_augmentProfile m r) p) with
  | none => rw [interleaveMPFun_of_none z x hw]; simp
  | some j => rw [interleaveMPFun_of_some z x hw]; simp

private lemma interleaveMPFun_data_orderEmb {k r : ℕ} {m : Fin k → ℕ}
    (z : Fin r → Fin (profileLen m + 1)) (x : MultiPerm m)
    {S : Finset (Fin (profileLen m + r))}
    (hS_eq : S = Finset.univ.filter fun p₀ : Fin (profileLen m + r) ↦ gapWordFn z p₀ = none)
    (hS : S.card = profileLen m) (i : Fin (profileLen m)) :
    interleaveMPFun z x
        ((finCongr (profileLen_augmentProfile m r)).symm (S.orderEmbOfFin hS i)) =
      (x.1 i).castAdd r := by
  subst hS_eq
  set S₀ := Finset.univ.filter fun p₀ : Fin (profileLen m + r) ↦ gapWordFn z p₀ = none
  set p₀ := S₀.orderEmbOfFin hS i
  have hpS := Finset.orderEmbOfFin_mem S₀ hS i
  have hp : gapWordFn z p₀ = none := (Finset.mem_filter.mp hpS).2
  set p := (finCongr (profileLen_augmentProfile m r)).symm p₀
  have hp₀ : finCongr (profileLen_augmentProfile m r) p = p₀ :=
    (finCongr (profileLen_augmentProfile m r)).apply_symm_apply p₀
  have hcnt : (⟨((gapWord (profileLen m) r z).take p.val).count none,
      count_none_take_lt_of_eq_none z (hp₀.symm ▸ hp)⟩ : Fin (profileLen m)) = i := by
    refine Fin.ext ?_; dsimp only [p]
    change ((gapWord (profileLen m) r z).take p₀.val).count none = i.val
    rw [count_none_take_gapWord, card_filter_lt_eq_rank S₀ hpS]
    exact congrArg Fin.val ((S₀.orderIsoOfFin rfl).symm_apply_apply ⟨i.val, hS.symm ▸ i.isLt⟩)
  rw [interleaveMPFun_of_none z x (hp₀.symm ▸ hp), hcnt]

lemma symCount_interleaveMPFun {k r : ℕ} {m : Fin k → ℕ}
    (z : Fin r → Fin (profileLen m + 1)) (x : MultiPerm m) (a : Fin (k + r)) :
    symCount (interleaveMPFun z x) a = augmentProfile m r a := by
  set e := finCongr (profileLen_augmentProfile m r)
  rw [symCount_def, augmentProfile_apply]
  split_ifs with ha
  · set S := Finset.univ.filter fun p₀ : Fin (profileLen m + r) ↦ gapWordFn z p₀ = none
    have hS : S.card = profileLen m := by
      rw [← count_ofFn_outer, ofFn_gapWordFn, count_none_gapWord]
    rw [← x.2 ⟨a.val, ha⟩, symCount_def]
    symm
    refine Finset.card_bij (fun i _ ↦ e.symm (S.orderEmbOfFin hS i)) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [interleaveMPFun_data_orderEmb z x rfl hS i, hi.2]
      rfl
    · intro i₁ _ i₂ _ h
      exact (S.orderEmbOfFin hS).injective (e.symm.injective h)
    · intro p hp
      have hp_eq := (Finset.mem_filter.mp hp).2
      have hlt : (interleaveMPFun z x p).val < k := hp_eq ▸ ha
      have hpS : e p ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (interleaveMPFun_lt_iff z x p).mp hlt⟩
      let i := (S.orderIsoOfFin hS).symm ⟨e p, hpS⟩
      have hi_emb : S.orderEmbOfFin hS i = e p := mpOrderEmbOfFin_symm_apply S hS ⟨e p, hpS⟩
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [hi_emb]⟩
      have hval := interleaveMPFun_data_orderEmb z x rfl hS i
      rw [hi_emb, e.symm_apply_apply, hp_eq] at hval
      exact Fin.ext (congrArg Fin.val hval).symm
  · let j : Fin r := ⟨a.val - k, by omega⟩
    have hsingleton : (Finset.univ.filter fun p ↦ interleaveMPFun z x p = a) =
        {e.symm (markerPos z j)} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hp
        cases hw : gapWordFn z (e p) with
        | none =>
          have := (interleaveMPFun_lt_iff z x p).mpr hw
          rw [hp] at this; exact absurd this ha
        | some j' =>
          have hv := congrArg Fin.val (hp.symm.trans (interleaveMPFun_of_some z x hw))
          have hj' : j' = j.val := by dsimp [j] at hv ⊢; omega
          have hm := (gapWordFn_eq_some_iff z (e p) j).mp (hj' ▸ hw)
          exact e.injective (hm.trans (e.apply_symm_apply _).symm)
      · rintro rfl
        have hw : gapWordFn z (e (e.symm (markerPos z j))) = some j.val := by
          rw [e.apply_symm_apply, gapWordFn_markerPos]
        rw [interleaveMPFun_of_some z x hw]
        exact Fin.ext (by dsimp [j]; omega)
    rw [hsingleton, Finset.card_singleton]

/-- Interleaved multipermutation $\mathrm{Int}^{\boldsymbol m}_z(x) \in
\mathcal{M}(\boldsymbol m^{+r})$ (`mp:subsec:systematic`). -/
def interleaveMP {k r : ℕ} {m : Fin k → ℕ} (z : Fin r → Fin (profileLen m + 1))
    (x : MultiPerm m) : MultiPerm (augmentProfile m r) :=
  ⟨interleaveMPFun z x, symCount_interleaveMPFun z x⟩

lemma interleaveMP_def {k r : ℕ} {m : Fin k → ℕ} (z : Fin r → Fin (profileLen m + 1))
    (x : MultiPerm m) :
    interleaveMP z x = ⟨interleaveMPFun z x, symCount_interleaveMPFun z x⟩ := by rfl

@[simp]
lemma interleaveMP_val {k r : ℕ} {m : Fin k → ℕ} (z : Fin r → Fin (profileLen m + 1))
    (x : MultiPerm m) : (interleaveMP z x).1 = interleaveMPFun z x := by rfl

/-- Full-systematic encoder predicate on $\mathcal{M}(\boldsymbol m) \to
\mathcal{M}(\boldsymbol m^{+r})$: injective and deleting marker symbols $\{k, \dots, k+r-1\}$
recovers $x$ identically (`mp:subsec:systematic`). -/
def IsMPFullSystematic {k r : ℕ} {m : Fin k → ℕ}
    (enc : MultiPerm m → MultiPerm (augmentProfile m r)) : Prop :=
  Function.Injective enc ∧
    ∀ x : MultiPerm m,
      filterSeq (enc x).1 (fun a : Fin (k + r) ↦ a.val < k) =
        (List.ofFn x.1).map (Fin.castAdd r)

lemma isMPFullSystematic_iff {k r : ℕ} {m : Fin k → ℕ}
    {enc : MultiPerm m → MultiPerm (augmentProfile m r)} :
    IsMPFullSystematic enc ↔
      Function.Injective enc ∧
        ∀ x : MultiPerm m,
          filterSeq (enc x).1 (fun a : Fin (k + r) ↦ a.val < k) =
            (List.ofFn x.1).map (Fin.castAdd r) := by rfl

private lemma filterSeq_eq_ofFn_subseq' {α : Type*} {m : ℕ} (f : Fin m → α) (P : α → Prop)
    [DecidablePred P] :
    filterSeq f P = List.ofFn (subseq f (Finset.univ.filter fun i : Fin m ↦ P (f i))) := by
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

lemma isMPFullSystematic_of_filterSeq {k r : ℕ} {m : Fin k → ℕ}
    {enc : MultiPerm m → MultiPerm (augmentProfile m r)}
    (h : ∀ x : MultiPerm m,
      filterSeq (enc x).1 (fun a : Fin (k + r) ↦ a.val < k) =
        (List.ofFn x.1).map (Fin.castAdd r)) :
    IsMPFullSystematic enc := by
  rw [isMPFullSystematic_iff]
  refine ⟨fun x₁ x₂ heq ↦ Subtype.ext (List.ofFn_injective ?_), h⟩
  exact List.map_injective_iff.mpr (Fin.castAdd_injective k r)
    ((h x₁).symm.trans ((congrArg (fun c ↦ filterSeq c.1 _) heq).trans (h x₂)))

/-- Deleting marker symbols $\{k, \dots, k+r-1\}$ from $\mathrm{Int}^{\boldsymbol m}_z(x)$
recovers $x$ (`mp:subsec:systematic`). -/
theorem filterSeq_interleaveMP {k r : ℕ} {m : Fin k → ℕ}
    (z : Fin r → Fin (profileLen m + 1)) (x : MultiPerm m) :
    filterSeq (interleaveMP z x).1 (fun a : Fin (k + r) ↦ a.val < k) =
      (List.ofFn x.1).map (Fin.castAdd r) := by
  rw [filterSeq_eq_ofFn_subseq']
  set e : Fin (profileLen (augmentProfile m r)) ≃o Fin (profileLen m + r) :=
    Fin.castOrderIso (profileLen_augmentProfile m r)
  set S := Finset.univ.filter fun p : Fin (profileLen (augmentProfile m r)) ↦
    ((interleaveMP z x).1 p).val < k
  set S₀ := Finset.univ.filter fun p₀ : Fin (profileLen m + r) ↦ gapWordFn z p₀ = none
  have hS₀ : S₀.card = profileLen m := by
    rw [← count_ofFn_outer, ofFn_gapWordFn, count_none_gapWord]
  have hS_map : S₀.map e.symm.toEmbedding = S := by
    ext p; simp only [S, S₀, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      interleaveMP_val, interleaveMPFun_lt_iff]
    exact ⟨fun ⟨p₀, hp₀, hp⟩ ↦ by rw [← hp]; exact hp₀,
      fun hp ↦ ⟨finCongr (profileLen_augmentProfile m r) p, hp, e.symm_apply_apply p⟩⟩
  have hScard : S.card = profileLen m := by rw [← hS_map, Finset.card_map, hS₀]
  have hord : S.orderEmbOfFin hScard = (S₀.orderEmbOfFin hS₀).trans e.symm.toOrderEmbedding := by
    symm
    exact Finset.orderEmbOfFin_unique' hScard fun i ↦ by
      rw [← hS_map]; exact Finset.mem_map.mpr ⟨_, Finset.orderEmbOfFin_mem S₀ hS₀ i, rfl⟩
  refine List.ext_getElem (by simp [hScard]) fun i hi₁ _ ↦ ?_
  have hi : i < profileLen m := by simpa [hScard] using hi₁
  rw [List.getElem_ofFn, subseq_apply, List.getElem_map, List.getElem_ofFn,
    mpOrderEmbOfFin_cast S rfl hScard ⟨i, by simpa using hi₁⟩ ⟨i, hi⟩ rfl, hord]
  exact interleaveMPFun_data_orderEmb z x rfl hS₀ ⟨i, hi⟩

/-- Any multipermutation encoder $x \mapsto \mathrm{Int}^{\boldsymbol m}_{z(x)}(x)$ is
full-systematic (`mp:subsec:systematic`). -/
theorem isMPFullSystematic_interleaveMP {k r : ℕ} {m : Fin k → ℕ}
    (zFn : MultiPerm m → (Fin r → Fin (profileLen m + 1))) :
    IsMPFullSystematic (fun x ↦ interleaveMP (zFn x) x) :=
  isMPFullSystematic_of_filterSeq fun x ↦ filterSeq_interleaveMP (zFn x) x

/-- Code redundancy $\mathrm{red}(\mathcal{C}) =
\log_2(|\mathcal{M}(\boldsymbol m)| / |\mathcal{C}|)$ of a fixed-composition multipermutation code
$\mathcal{C} \subseteq \mathcal{M}(\boldsymbol m)$. -/
noncomputable def mpCodeRedundancy {k : ℕ} (m : Fin k → ℕ) (C : Finset (MultiPerm m)) : ℝ :=
  Real.logb 2 ((Fintype.card (MultiPerm m) : ℝ) / (C.card : ℝ))

lemma mpCodeRedundancy_def {k : ℕ} (m : Fin k → ℕ) (C : Finset (MultiPerm m)) :
    mpCodeRedundancy m C =
      Real.logb 2 ((Fintype.card (MultiPerm m) : ℝ) / (C.card : ℝ)) := by rfl

/-- Encoder redundancy $\mathrm{red}(\mathrm{Enc}) =
\log_2(|\mathcal{M}(\boldsymbol m^{+r})| / |\mathcal{M}(\boldsymbol m)|)$ for a full-systematic
multipermutation encoder adding `r` singleton markers. -/
noncomputable def mpEncoderRedundancy {k : ℕ} (m : Fin k → ℕ) (r : ℕ) : ℝ :=
  Real.logb 2 ((Fintype.card (MultiPerm (augmentProfile m r)) : ℝ) /
    (Fintype.card (MultiPerm m) : ℝ))

lemma mpEncoderRedundancy_def {k : ℕ} (m : Fin k → ℕ) (r : ℕ) :
    mpEncoderRedundancy m r =
      Real.logb 2 ((Fintype.card (MultiPerm (augmentProfile m r)) : ℝ) /
        (Fintype.card (MultiPerm m) : ℝ)) := by rfl

private lemma card_multiPerm_pos {k : ℕ} (m : Fin k → ℕ) : 0 < Fintype.card (MultiPerm m) := by
  by_contra h
  have h0 : Fintype.card (MultiPerm m) = 0 := by omega
  have hc := card_multiPerm m
  rw [h0, zero_mul] at hc
  exact (Nat.factorial_pos (profileLen m)).ne hc

/-- Exact identity `mpEncoderRedundancy m r = encoderRedundancy (profileLen m) r` via
$|\mathcal{M}(\boldsymbol m^{+r})| / |\mathcal{M}(\boldsymbol m)| = (n + r)! / n!$. -/
theorem mpEncoderRedundancy_eq_encoderRedundancy {k : ℕ} (m : Fin k → ℕ) (r : ℕ) :
    mpEncoderRedundancy m r = encoderRedundancy (profileLen m) r := by
  have hm_pos : 0 < Fintype.card (MultiPerm m) := card_multiPerm_pos m
  have hn_pos : 0 < (profileLen m).factorial := Nat.factorial_pos (profileLen m)
  have hmul : (Fintype.card (MultiPerm (augmentProfile m r)) : ℝ) *
      ((profileLen m).factorial : ℝ) =
      (Fintype.card (MultiPerm m) : ℝ) * ((profileLen m + r).factorial : ℝ) := by
    exact_mod_cast card_multiPerm_augmentProfile_mul m r
  rw [mpEncoderRedundancy_def, encoderRedundancy_def]
  congr 1
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linarith

/-- For any injective encoder `enc : MultiPerm m → MultiPerm (augmentProfile m r)`, the redundancy
of its image codebook equals `encoderRedundancy (profileLen m) r` (`eq:red_mp`). -/
theorem mpCodeRedundancy_image_eq_encoderRedundancy {k r : ℕ} {m : Fin k → ℕ}
    {enc : MultiPerm m → MultiPerm (augmentProfile m r)} (hinj : Function.Injective enc) :
    mpCodeRedundancy (augmentProfile m r) (Finset.univ.image enc) =
      encoderRedundancy (profileLen m) r := by
  rw [mpCodeRedundancy_def, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    ← mpEncoderRedundancy_def, mpEncoderRedundancy_eq_encoderRedundancy]

/-! ### 2. Compatibility With the Projected Outer Channel (`mp:lem:outer-compatibility`) -/

/-- Map an SID output over `Fin s` to a stable outer word by sending data symbols `< k` to `none`
($D$) and marker symbols `k + j` to `some j` (`mp:lem:outer-compatibility` (i)). -/
def mpToStableOuter (k : ℕ) {s : ℕ} (y : List (Fin s)) : List OuterSym :=
  y.map fun a ↦ if a.val < k then none else some (a.val - k)

lemma mpToStableOuter_def (k : ℕ) {s : ℕ} (y : List (Fin s)) :
    mpToStableOuter k y = y.map fun a ↦ if a.val < k then none else some (a.val - k) := by rfl

private lemma delSIDList_comp_finCongr {α : Type*} {a b : ℕ} (h : a = b)
    (I : Finset (Fin a)) (f : Fin b → α) :
    delSIDList I (f ∘ finCongr h) = delSIDList (I.map (finCongr h).toEmbedding) f := by
  subst h
  have hid : (finCongr (rfl : a = a)).toEmbedding = Function.Embedding.refl (Fin a) := rfl
  rw [hid, Finset.map_refl]
  rfl

/-- **Outer Compatibility (Part (i): Exact SID Word)** (`mp:lem:outer-compatibility` (i)):
replacing surviving data symbols `< k` with $D$ and surviving markers `k + j` with `j` in an SID
descendant of $\mathrm{Int}^{\boldsymbol m}_z(x)$ yields the corresponding SID descendant of
$W_n(z)$. -/
theorem mpToStableOuter_mpDelSID_interleaveMP {k r : ℕ} {m : Fin k → ℕ}
    (z : Fin r → Fin (profileLen m + 1)) (x : MultiPerm m)
    (I : Finset (Fin (profileLen (augmentProfile m r)))) :
    mpToStableOuter k (mpDelSID I (interleaveMP z x).1) =
      delSIDList (I.map (finCongr (profileLen_augmentProfile m r)).toEmbedding)
        (gapWordFn z) := by
  have hpt : ((fun a : Fin (k + r) ↦ if a.val < k then none else some (a.val - k)) ∘
      (interleaveMP z x).1) = gapWordFn z ∘ finCongr (profileLen_augmentProfile m r) := by
    funext p
    rw [Function.comp_apply, Function.comp_apply, interleaveMP_val]
    cases hw : gapWordFn z (finCongr (profileLen_augmentProfile m r) p) with
    | none => rw [interleaveMPFun_of_none z x hw]; simp
    | some j => rw [interleaveMPFun_of_some z x hw]; simp
  have hmap : (delSIDList I (interleaveMP z x).1).map
      (fun a : Fin (k + r) ↦ if a.val < k then none else some (a.val - k)) =
      delSIDList I (((fun a : Fin (k + r) ↦ if a.val < k then none else some (a.val - k)) ∘
        (interleaveMP z x).1)) := by
    simp [delSIDList_def, List.map_ofFn, Function.comp_def]
  rw [mpToStableOuter_def, mpDelSID_def, hmap, hpt, delSIDList_comp_finCongr]

/-- **Outer Compatibility (Part (i): Outer Ball Membership)** (`mp:lem:outer-compatibility` (i)):
for any up-to-$t$ SID descendant `y` of $\mathrm{Int}^{\boldsymbol m}_z(x)$, masking and relabeling
`mpToStableOuter k y` produces a word in $\mathcal{T}_{\le t}(z)$. -/
theorem sidOuterProject_mpToStableOuter_mem {k r t : ℕ} {m : Fin k → ℕ}
    (z : Fin r → Fin (profileLen m + 1)) (x : MultiPerm m) {y : List (Fin (k + r))}
    (hy : y ∈ mpSIDDescendantsLe t (interleaveMP z x).1) :
    sidOuterProject (profileLen m) r (mpToStableOuter k y) ∈
      projectedOuterSet (profileLen m) r t z := by
  obtain ⟨d, hd, hyd⟩ := mem_mpSIDDescendantsLe_iff.mp hy
  obtain ⟨I, hI, rfl⟩ := mem_mpSIDDescendantsExact_iff.mp hyd
  rw [mpToStableOuter_mpDelSID_interleaveMP]
  exact sidOuterProject_mem_projectedOuterSet z (by rw [Finset.card_map, hI]; exact hd)

/-- Extract the surviving data subsequence $y|_{[k]}$ from a received list over `Fin (k + r)`. -/
def mpExtractDataSID (k r : ℕ) (y : List (Fin (k + r))) : List (Fin k) :=
  y.filterMap fun a ↦ if h : a.val < k then some ⟨a.val, h⟩ else none

lemma mpExtractDataSID_def (k r : ℕ) (y : List (Fin (k + r))) :
    mpExtractDataSID k r y =
      y.filterMap fun a ↦ if h : a.val < k then some ⟨a.val, h⟩ else none := by rfl

private lemma mpExtractDataSID_ofFn_interleaveMP {k r : ℕ} {m : Fin k → ℕ}
    (z : Fin r → Fin (profileLen m + 1)) (x : MultiPerm m) :
    mpExtractDataSID k r (List.ofFn (interleaveMP z x).1) = List.ofFn x.1 := by
  have hflt : mpExtractDataSID k r
      ((List.ofFn (interleaveMP z x).1).filter fun a ↦ decide (a.val < k)) =
      mpExtractDataSID k r (List.ofFn (interleaveMP z x).1) := by
    rw [mpExtractDataSID_def, mpExtractDataSID_def]
    induction List.ofFn (interleaveMP z x).1 with
    | nil => rfl
    | cons a l ih => by_cases h : a.val < k <;> simp [h, ih]
  rw [← hflt, ← filterSeq_def, filterSeq_interleaveMP, mpExtractDataSID_def, List.filterMap_map]
  have hcomp : ((fun a : Fin (k + r) ↦ if h : a.val < k then some ⟨a.val, h⟩ else none) ∘
      Fin.castAdd r) = some := by funext a; simp
  rw [hcomp, List.filterMap_some]

private lemma length_mpExtractDataSID (k r : ℕ) (y : List (Fin (k + r))) :
    (mpExtractDataSID k r y).length = (y.filter fun a ↦ decide (a.val < k)).length := by
  rw [mpExtractDataSID_def]
  induction y with
  | nil => rfl
  | cons a l ih => by_cases h : a.val < k <;> simp [h, ih]

/-- Extracting data symbols `< k` from `mpDelSID I (interleaveMP z x).1` yields an exact-$\delta$
SID descendant of `x.1`, where $\delta$ is the number of deleted data occurrences. -/
theorem mpExtractDataSID_mpDelSID_interleaveMP {k r : ℕ} {m : Fin k → ℕ}
    (z : Fin r → Fin (profileLen m + 1)) (x : MultiPerm m)
    (I : Finset (Fin (profileLen (augmentProfile m r)))) :
    let I' := I.map (finCongr (profileLen_augmentProfile m r)).toEmbedding
    mpExtractDataSID k r (mpDelSID I (interleaveMP z x).1) ∈
      mpSIDDescendantsExact (I'.card - (deletedMarkers z I').card) x.1 := by
  intro I'
  obtain ⟨hsurv, hδn⟩ := card_survivingData_eq z I'
  have hsub : List.Sublist (mpExtractDataSID k r (mpDelSID I (interleaveMP z x).1))
      (List.ofFn x.1) := by
    rw [← mpExtractDataSID_ofFn_interleaveMP z x, mpExtractDataSID_def, mpExtractDataSID_def,
      mpDelSID_def]
    exact (delSIDList_sublist I (interleaveMP z x).1).filterMap _
  have hlen : (mpExtractDataSID k r (mpDelSID I (interleaveMP z x).1)).length =
      profileLen m - (I'.card - (deletedMarkers z I').card) := by
    set e := finCongr (profileLen_augmentProfile m r)
    rw [length_mpExtractDataSID, mpDelSID_def, delSIDList_eq_filter, List.filter_map,
      List.length_map, List.filter_filter,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _), ← hsurv]
    refine Finset.card_bij (fun p _ ↦ e p) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
    · intro p hp
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        Bool.and_eq_true, Function.comp_apply, decide_eq_true_eq, interleaveMP_val,
        interleaveMPFun_lt_iff] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr fun hm ↦ hp.2 <| by
        rcases Finset.mem_map.mp hm with ⟨q, hq, hqe⟩
        exact e.injective hqe ▸ hq, hp.1⟩
    · intro p₀ hp₀
      rcases Finset.mem_filter.mp hp₀ with ⟨hp₀Ic, hp₀none⟩
      refine ⟨e.symm p₀, ?_, e.apply_symm_apply p₀⟩
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        Bool.and_eq_true, Function.comp_apply, decide_eq_true_eq, interleaveMP_val,
        interleaveMPFun_lt_iff]
      rw [e.apply_symm_apply]
      exact ⟨hp₀none, fun hm ↦ Finset.mem_compl.mp hp₀Ic
        (Finset.mem_map.mpr ⟨e.symm p₀, hm, e.apply_symm_apply p₀⟩)⟩
  obtain ⟨J, hJ⟩ := exists_finset_ofFn_subseq_eq_of_sublist x.1 hsub
  have hJc : J.card = profileLen m - (I'.card - (deletedMarkers z I').card) := by
    have := congrArg List.length hJ; simpa using this.trans hlen
  exact mem_mpSIDDescendantsExact_iff.mpr
    ⟨Jᶜ, by rw [Finset.card_compl, Fintype.card_fin, hJc]; omega,
     by rw [mpDelSID_def, delSIDList_eq_ofFn_subseq, compl_compl, hJ]⟩

/-- Restricting any up-to-$t$ SID descendant of $\mathrm{Int}^{\boldsymbol m}_z(x)$ to $[k]$ yields
an up-to-$t$ SID descendant of $x$. -/
theorem mpExtractDataSID_mem_mpSIDDescendantsLe {k r t : ℕ} {m : Fin k → ℕ}
    (z : Fin r → Fin (profileLen m + 1)) (x : MultiPerm m) {y : List (Fin (k + r))}
    (hy : y ∈ mpSIDDescendantsLe t (interleaveMP z x).1) :
    mpExtractDataSID k r y ∈ mpSIDDescendantsLe t x.1 := by
  obtain ⟨d, hd, hyd⟩ := mem_mpSIDDescendantsLe_iff.mp hy
  obtain ⟨I, hI, rfl⟩ := mem_mpSIDDescendantsExact_iff.mp hyd
  have hex := mpExtractDataSID_mpDelSID_interleaveMP z x I
  have hcard : (I.map (finCongr (profileLen_augmentProfile m r)).toEmbedding).card -
      (deletedMarkers z (I.map (finCongr (profileLen_augmentProfile m r)).toEmbedding)).card ≤
      t := by rw [Finset.card_map, hI]; omega
  exact mem_mpSIDDescendantsLe_iff.mpr ⟨_, hcard, hex⟩

private lemma castAdd_lt_castAdd_iff {a b : ℕ} (x y : Fin a) :
    x.castAdd b < y.castAdd b ↔ x < y := Iff.rfl

/-- **Outer Compatibility (Part (ii): Stable Lift Identity)** (`mp:lem:outer-compatibility` (ii)):
$\mathrm{Lift}(\mathrm{Int}^{\boldsymbol m}_z(x)) = \mathrm{Int}_z(\mathrm{Lift}(x))$. -/
theorem stableLift_interleaveMP {k r : ℕ} {m : Fin k → ℕ}
    (z : Fin r → Fin (profileLen m + 1)) (x : MultiPerm m) :
    (finCongr (profileLen_augmentProfile m r)).permCongr (stableLift (interleaveMP z x).1) =
      interleavePerm z (stableLift x.1) := by
  let n := profileLen m
  set e := finCongr (profileLen_augmentProfile m r)
  set σ := interleavePerm z (stableLift x.1)
  refine (eq_std_of_lt_iff σ.injective fun p q ↦ ?_).trans (std_perm σ)
  change e (stableLift (interleaveMP z x).1 (e.symm p)) <
      e (stableLift (interleaveMP z x).1 (e.symm q)) ↔
    interleavePerm z (stableLift x.1) p < interleavePerm z (stableLift x.1) q
  have he_lt : ∀ a b, e a < e b ↔ a < b := fun _ _ ↦ Iff.rfl
  have he_symm_lt : e.symm p < e.symm q ↔ p < q := Iff.rfl
  rw [he_lt, stableLift_lt_iff, he_symm_lt, interleaveMP_val, interleavePerm_apply,
    interleavePerm_apply]
  have hep : e (e.symm p) = p := e.apply_symm_apply p
  have heq_q : e (e.symm q) = q := e.apply_symm_apply q
  cases hp : gapWordFn z p <;> cases hq : gapWordFn z q
  · rw [interleaveMPFun_of_none z x (hep.symm ▸ hp),
      interleaveMPFun_of_none z x (heq_q.symm ▸ hq),
      interleaveFun_of_none z (stableLift x.1) hp,
      interleaveFun_of_none z (stableLift x.1) hq]
    set S := Finset.univ.filter fun i : Fin (n + r) ↦ gapWordFn z i = none
    set ip : Fin n := ⟨((gapWord n r z).take (e.symm p).val).count none,
      count_none_take_lt_of_eq_none z (hep.symm ▸ hp)⟩
    set iq : Fin n := ⟨((gapWord n r z).take (e.symm q).val).count none,
      count_none_take_lt_of_eq_none z (heq_q.symm ▸ hq)⟩
    have hip_eq : (⟨((gapWord n r z).take p.val).count none,
        count_none_take_lt_of_eq_none z hp⟩ : Fin n) = ip := rfl
    have hiq_eq : (⟨((gapWord n r z).take q.val).count none,
        count_none_take_lt_of_eq_none z hq⟩ : Fin n) = iq := rfl
    rw [hip_eq, hiq_eq]
    have hip_lt : ip < iq ↔ p < q := by
      rw [Fin.lt_def]
      change ((gapWord n r z).take p.val).count none <
        ((gapWord n r z).take q.val).count none ↔ p < q
      rw [count_none_take_gapWord, count_none_take_gapWord,
        card_filter_lt_eq_rank S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩),
        card_filter_lt_eq_rank S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩),
        ← Fin.lt_def, (S.orderIsoOfFin rfl).symm.lt_iff_lt]
      rfl
    rw [castAdd_lt_castAdd_iff, castAdd_lt_castAdd_iff, (Fin.castAdd_injective _ _).eq_iff,
      ← hip_lt, ← stableLift_lt_iff]
  · rename_i j
    rw [interleaveMPFun_of_none z x (hep.symm ▸ hp),
      interleaveMPFun_of_some z x (heq_q.symm ▸ hq)]
    have h1 : ((x.1 ⟨((gapWord n r z).take (e.symm p).val).count none,
        count_none_take_lt_of_eq_none z (hep.symm ▸ hp)⟩).castAdd r : Fin (k + r)) <
        ⟨k + j, by have := gapWordFn_some_lt z (heq_q.symm ▸ hq); omega⟩ := by
      rw [Fin.lt_def, Fin.val_castAdd]
      exact lt_of_lt_of_le (Fin.is_lt _) (Nat.le_add_right k j)
    have h2 : interleaveFun z (stableLift x.1) p < interleaveFun z (stableLift x.1) q := by
      rw [Fin.lt_def, interleaveFun_of_none z _ hp, interleaveFun_of_some z _ hq, Fin.val_castAdd]
      exact lt_of_lt_of_le (Fin.is_lt _) (Nat.le_add_right _ j)
    exact iff_of_true (Or.inl h1) h2
  · rename_i i
    rw [interleaveMPFun_of_some z x (hep.symm ▸ hp),
      interleaveMPFun_of_none z x (heq_q.symm ▸ hq)]
    refine iff_of_false ?_ ?_
    · rintro (hlt | ⟨heq', _⟩)
      · rw [Fin.lt_def, Fin.val_castAdd] at hlt
        exact absurd hlt (not_lt.mpr (le_trans (le_of_lt (Fin.is_lt _)) (Nat.le_add_right k i)))
      · have hv := congrArg Fin.val heq'
        rw [Fin.val_castAdd] at hv
        exact absurd hv (ne_of_gt (lt_of_lt_of_le (Fin.is_lt _) (Nat.le_add_right k i)))
    · rw [Fin.lt_def, interleaveFun_of_some z _ hp, interleaveFun_of_none z _ hq, Fin.val_castAdd]
      exact not_lt.mpr (le_trans (le_of_lt (Fin.is_lt _)) (Nat.le_add_right _ i))
  · rename_i i j
    rw [interleaveMPFun_of_some z x (hep.symm ▸ hp),
      interleaveMPFun_of_some z x (heq_q.symm ▸ hq)]
    rw [show (interleaveFun z (stableLift x.1) p < interleaveFun z (stableLift x.1) q) ↔
        (interleaveFun z (stableLift x.1) p).val < (interleaveFun z (stableLift x.1) q).val from
        Fin.lt_def,
      interleaveFun_of_some z _ hp, interleaveFun_of_some z _ hq]
    simp only [Fin.lt_def, Fin.ext_iff]
    constructor
    · rintro (hlt | ⟨heq', hpq⟩)
      · omega
      · have hij : i = j := by omega
        exact absurd (gapWordFn_some_injective z hp (hij ▸ hq)) (Fin.lt_def.mpr hpq).ne
    · intro hlt
      exact Or.inl (by omega)

private lemma pidDescendantsExact_permCongr_cast {a b s : ℕ} (h : a = b)
    {π : Equiv.Perm (Fin a)} {τ : Equiv.Perm (Fin (a - s))} (hτ : τ ∈ pidDescendantsExact s π) :
    (finCongr (congrArg (· - s) h)).permCongr τ ∈
      pidDescendantsExact s ((finCongr h).permCongr π) := by
  subst h
  have hr1 : (finCongr (rfl : a = a)).permCongr π = π := by ext i; rfl
  have hr2 : (finCongr (rfl : a - s = a - s)).permCongr τ = τ := by ext i; rfl
  rwa [hr1, hr2]

/-- **Outer Compatibility (Part (ii): Outer Ball Membership)** (`mp:lem:outer-compatibility` (ii)):
for any $d$-PID descendant `y` ($d \le t$) of $\mathrm{Int}^{\boldsymbol m}_z(x)$,
$\Theta_n(\mathrm{Lift}(y)) \in \mathcal{T}_{\le t}(z)$. -/
theorem thetaProj_stdPerm_mem_projectedOuterSet {k r t d : ℕ} {m : Fin k → ℕ} (hd : d ≤ t)
    (z : Fin r → Fin (profileLen m + 1)) (x : MultiPerm m) {y : List ℕ}
    (hy : y ∈ mpPIDDescendantsExact d (interleaveMP z x).1) :
    thetaProj (profileLen m) y.stdPerm ∈ projectedOuterSet (profileLen m) r t z := by
  have hlift := pidDescendantsExact_permCongr_cast (profileLen_augmentProfile m r)
    (stableLift_delPID_mem hy)
  rw [stableLift_interleaveMP] at hlift
  have hproj := thetaProj_mem_projectedOuterSet hd z (stableLift x.1) hlift
  rwa [thetaProj_permCongr, thetaProj_permCongr] at hproj

/-- Up-to-$t$ wrapper of `thetaProj_stdPerm_mem_projectedOuterSet`. -/
theorem thetaProj_stdPerm_mem_projectedOuterSet_of_le {k r t : ℕ} {m : Fin k → ℕ}
    (z : Fin r → Fin (profileLen m + 1)) (x : MultiPerm m) {y : List ℕ}
    (hy : y ∈ mpPIDDescendantsLe t (interleaveMP z x).1) :
    thetaProj (profileLen m) y.stdPerm ∈ projectedOuterSet (profileLen m) r t z := by
  obtain ⟨d, hd, hyd⟩ := mem_mpPIDDescendantsLe_iff.mp hy
  exact thetaProj_stdPerm_mem_projectedOuterSet hd z x hyd

/-- Unique outer dictionary recovery under SIDs (`mp:lem:outer-compatibility`). -/
theorem outerDictLookup_mpSID_eq_some {k r t : ℕ} {m : Fin k → ℕ} (hr : 2 * t ≤ r)
    {z : Fin r → Fin (profileLen m + 1)} (hz : z ∈ outerCodeClass (profileLen m) r t)
    (x : MultiPerm m) {y : List (Fin (k + r))}
    (hy : y ∈ mpSIDDescendantsLe t (interleaveMP z x).1) :
    outerDictLookup t (outerCodeClass (profileLen m) r t)
      (sidOuterProject (profileLen m) r (mpToStableOuter k y)) = some z :=
  outerDictLookup_outerCodeClass_eq_some hr hz (sidOuterProject_mpToStableOuter_mem z x hy)

/-- Unique outer dictionary recovery under PIDs (`mp:lem:outer-compatibility`). -/
theorem outerDictLookup_mpPID_eq_some {k r t : ℕ} {m : Fin k → ℕ} (hr : 2 * t ≤ r)
    {z : Fin r → Fin (profileLen m + 1)} (hz : z ∈ outerCodeClass (profileLen m) r t)
    (x : MultiPerm m) {y : List ℕ}
    (hy : y ∈ mpPIDDescendantsLe t (interleaveMP z x).1) :
    outerDictLookup t (outerCodeClass (profileLen m) r t)
      (thetaProj (profileLen m) y.stdPerm) = some z :=
  outerDictLookup_outerCodeClass_eq_some hr hz
    (thetaProj_stdPerm_mem_projectedOuterSet_of_le z x hy)

/-! ### 3. Common PID Output Induces Common Data Subsequence (`mp:lem:common-data-pid`) -/

private lemma mstd_lt_dataClass_iff {k r s : ℕ} (u : Fin s → Fin (k + r)) (i : Fin s) :
    mstd u i < ((Finset.univ.image u).filter fun b : Fin (k + r) ↦ b.val < k).card ↔
      (u i).val < k := by
  set D := (Finset.univ.image u).filter fun b : Fin (k + r) ↦ b.val < k
  rw [mstd_apply]
  constructor
  · intro hlt
    by_contra hge
    have hsub : D ⊆ (Finset.univ.image u).filter (· < u i) := fun b hb ↦ by
      rcases Finset.mem_filter.mp hb with ⟨hbU, hbk⟩
      exact Finset.mem_filter.mpr ⟨hbU, Fin.lt_def.mpr (by omega)⟩
    exact absurd (Finset.card_le_card hsub) (not_le_of_gt hlt)
  · intro hlt
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun b hb ↦ ?_, fun heq ↦ ?_⟩)
    · rcases Finset.mem_filter.mp hb with ⟨hbU, hbu⟩
      exact Finset.mem_filter.mpr ⟨hbU, lt_trans (Fin.lt_def.mp hbu) hlt⟩
    · have hui : u i ∈ D :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem u (Finset.mem_univ i), hlt⟩
      rw [← heq] at hui
      exact lt_irrefl (u i) (Finset.mem_filter.mp hui).2

private lemma mem_ofFn_mstd_of_lt_card {α : Type*} [LinearOrder α] {s : ℕ} (u : Fin s → α)
    {c : ℕ} (hc : c < (Finset.univ.image u).card) : c ∈ List.ofFn (mstd u) := by
  set S := Finset.univ.image u
  have hbS : S.orderEmbOfFin rfl ⟨c, hc⟩ ∈ S := Finset.orderEmbOfFin_mem S rfl ⟨c, hc⟩
  obtain ⟨i, _, hui⟩ := Finset.mem_image.mp hbS
  refine List.mem_ofFn.mpr ⟨i, ?_⟩
  rw [mstd_apply, show u i = S.orderEmbOfFin rfl ⟨c, hc⟩ from hui, card_filter_lt_eq_rank S hbS]
  exact congrArg Fin.val ((S.orderIsoOfFin rfl).symm_apply_apply ⟨c, hc⟩)

private lemma mstd_eq_self_of_forall_lt_mem {s a₀ : ℕ} (w : Fin s → ℕ)
    (hlt : ∀ j : Fin s, w j < a₀) (hsurj : ∀ c < a₀, ∃ j : Fin s, w j = c) :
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

private lemma mpFilterLt_mem_mpPIDDescendantsExact {k r : ℕ} {m : Fin k → ℕ}
    (z : Fin r → Fin (profileLen m + 1)) (x : MultiPerm m)
    (I : Finset (Fin (profileLen (augmentProfile m r)))) {a₀ : ℕ}
    (ha₀ : a₀ ≤ ((Finset.univ.image (delSID I (interleaveMP z x).1)).filter
      fun b : Fin (k + r) ↦ b.val < k).card)
    (hmem : ∀ c < a₀, c ∈ mpDelPID I (interleaveMP z x).1) :
    let v := (mpDelPID I (interleaveMP z x).1).filter (fun c ↦ decide (c < a₀))
    v ∈ mpPIDDescendantsExact (profileLen m - v.length) x.1 := by
  intro v
  let u := delSID I (interleaveMP z x).1
  let P := Finset.univ.filter
    fun i : Fin (profileLen (augmentProfile m r) - I.card) ↦ mstd u i < a₀
  have hv_eq : v = List.ofFn (subseq (mstd u) P) := by
    dsimp only [v]
    rw [mpDelPID_def, ← filterSeq_def, filterSeq_eq_ofFn_subseq']
  have hv_len : v.length = P.card := by rw [hv_eq, List.length_ofFn]
  have hIc : Iᶜ.card = profileLen (augmentProfile m r) - I.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  let eN : Fin (profileLen (augmentProfile m r)) ≃o Fin (profileLen m + r) :=
    Fin.castOrderIso (profileLen_augmentProfile m r)
  let Sdata := Finset.univ.filter fun p₀ : Fin (profileLen m + r) ↦ gapWordFn z p₀ = none
  have hSdata : Sdata.card = profileLen m := by
    rw [← count_ofFn_outer, ofFn_gapWordFn, count_none_gapWord]
  have hf_mem : ∀ j : Fin P.card,
      eN (Iᶜ.orderEmbOfFin hIc (P.orderEmbOfFin rfl j)) ∈ Sdata := fun j ↦ by
    have hjP : P.orderEmbOfFin rfl j ∈ P := Finset.orderEmbOfFin_mem P rfl j
    have hlt_u : (u (P.orderEmbOfFin rfl j)).val < k :=
      (mstd_lt_dataClass_iff u _).mp (lt_of_lt_of_le (Finset.mem_filter.mp hjP).2 ha₀)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (interleaveMPFun_lt_iff z x _).mp hlt_u⟩
  obtain ⟨g, hg_emb⟩ : ∃ g : Fin P.card ↪o Fin (profileLen m), ∀ j : Fin P.card,
      Sdata.orderEmbOfFin hSdata (g j) =
        eN (Iᶜ.orderEmbOfFin hIc (P.orderEmbOfFin rfl j)) := by
    refine ⟨OrderEmbedding.ofStrictMono
      (fun j ↦ (Sdata.orderIsoOfFin hSdata).symm
        ⟨eN (Iᶜ.orderEmbOfFin hIc (P.orderEmbOfFin rfl j)), hf_mem j⟩)
      (fun a b hab ↦ (Sdata.orderIsoOfFin hSdata).symm.lt_iff_lt.mpr
        (Subtype.mk_lt_mk.mpr (eN.lt_iff_lt.mpr
          ((Iᶜ.orderEmbOfFin hIc).lt_iff_lt.mpr ((P.orderEmbOfFin rfl).lt_iff_lt.mpr hab))))),
      fun j ↦ mpOrderEmbOfFin_symm_apply Sdata hSdata _⟩
  have hg_val : ∀ j : Fin P.card,
      (x.1 (g j)).castAdd r = subseq u P j := fun j ↦ by
    have hsymm : (finCongr (profileLen_augmentProfile m r)).symm
        (eN (Iᶜ.orderEmbOfFin hIc (P.orderEmbOfFin rfl j))) =
        Iᶜ.orderEmbOfFin hIc (P.orderEmbOfFin rfl j) :=
      Fin.ext rfl
    have h2 := interleaveMPFun_data_orderEmb z x rfl hSdata (g j)
    rw [hg_emb j, hsymm] at h2
    exact h2.symm
  let K : Finset (Fin (profileLen m)) := Finset.univ.map g.toEmbedding
  have hK : K.card = P.card := by simp [K]
  have hPn : P.card ≤ profileLen m :=
    hK ▸ (Finset.card_le_univ K).trans_eq (Fintype.card_fin _)
  let J : Finset (Fin (profileLen m)) := Kᶜ
  have hJ : J.card = profileLen m - v.length := by
    rw [Finset.card_compl, Fintype.card_fin, hK, hv_len]
  have hJc : Jᶜ.card = profileLen m - J.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hlenJ : P.card = profileLen m - J.card := by omega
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
  have hcast : ∀ i : Fin (profileLen m - J.card),
      (Fin.castOrderIso hlenJ.symm).toOrderEmbedding i = finCongr hlenJ.symm i :=
    fun _ ↦ rfl
  have hmstd_del : mstd (delSID J x.1) = subseq (mstd u) P ∘ finCongr hlenJ.symm := by
    refine (mstd_eq_of_lt_iff (v := subseq (mstd u) P ∘ finCongr hlenJ.symm) fun i j ↦ ?_).trans
      (funext fun i ↦ (mstd_comp_equiv (finCongr hlenJ.symm) (subseq (mstd u) P) i).trans
        (congrFun hmstd_w (finCongr hlenJ.symm i)))
    simp only [delSID_apply, hordK, Function.comp_apply, RelEmbedding.trans_apply, hcast,
      subseq_apply]
    rw [← castAdd_lt_castAdd_iff, hg_val, hg_val, subseq_apply, subseq_apply,
      ← mstd_lt_iff u]
  refine mem_mpPIDDescendantsExact_iff.mpr ⟨J, hJ, ?_⟩
  rw [mpDelPID_def, hmstd_del, hv_eq, ofFn_comp_finCongr]

private lemma mpFilterLt_self_count {k r : ℕ} {m : Fin k → ℕ}
    (z : Fin r → Fin (profileLen m + 1)) (x : MultiPerm m)
    (I : Finset (Fin (profileLen (augmentProfile m r)))) :
    let u := delSID I (interleaveMP z x).1
    let a := ((Finset.univ.image u).filter fun b : Fin (k + r) ↦ b.val < k).card
    let v := (mpDelPID I (interleaveMP z x).1).filter (fun c ↦ decide (c < a))
    profileLen m - v.length ≤ I.card ∧ (∀ c < a, c ∈ mpDelPID I (interleaveMP z x).1) := by
  intro u a v
  have hmem : ∀ c < a, c ∈ mpDelPID I (interleaveMP z x).1 := fun c hc ↦
    mem_ofFn_mstd_of_lt_card u (lt_of_lt_of_le hc (Finset.card_filter_le _ _))
  set e := finCongr (profileLen_augmentProfile m r)
  set I' := I.map e.toEmbedding
  obtain ⟨hsurv, hδn⟩ := card_survivingData_eq z I'
  have hIc : Iᶜ.card = profileLen (augmentProfile m r) - I.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  have hv_eq : v = List.ofFn (subseq (mstd u)
      (Finset.univ.filter fun i ↦ mstd u i < a)) := by
    dsimp only [v]
    rw [mpDelPID_def, ← filterSeq_def, filterSeq_eq_ofFn_subseq']
  have hv_card : v.length = profileLen m - (I'.card - (deletedMarkers z I').card) := by
    rw [hv_eq, List.length_ofFn, ← hsurv]
    refine Finset.card_bij (fun i _ ↦ e (Iᶜ.orderEmbOfFin hIc i)) ?_
      (fun _ _ _ _ h ↦ (Iᶜ.orderEmbOfFin hIc).injective (e.injective h)) ?_
    · intro i hi
      have hlt : (u i).val < k := (mstd_lt_dataClass_iff u i).mp (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr fun hm ↦ ?_,
        (interleaveMPFun_lt_iff z x _).mp hlt⟩
      rcases Finset.mem_map.mp hm with ⟨q, hq, hqe⟩
      exact Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Iᶜ hIc i) (e.injective hqe ▸ hq)
    · intro p₀ hp₀
      rcases Finset.mem_filter.mp hp₀ with ⟨hp₀Ic, hp₀none⟩
      have hqIc : e.symm p₀ ∈ Iᶜ := Finset.mem_compl.mpr fun hm ↦
        Finset.mem_compl.mp hp₀Ic (Finset.mem_map.mpr ⟨e.symm p₀, hm, e.apply_symm_apply p₀⟩)
      let i := (Iᶜ.orderIsoOfFin hIc).symm ⟨e.symm p₀, hqIc⟩
      have hi_emb : Iᶜ.orderEmbOfFin hIc i = e.symm p₀ :=
        mpOrderEmbOfFin_symm_apply Iᶜ hIc ⟨e.symm p₀, hqIc⟩
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mstd_lt_dataClass_iff u i).mpr ?_⟩,
        by rw [hi_emb, e.apply_symm_apply]⟩
      change (interleaveMPFun z x (Iᶜ.orderEmbOfFin hIc i)).val < k
      rw [interleaveMPFun_lt_iff, hi_emb, e.apply_symm_apply]
      exact hp₀none
  have hI'card : I'.card = I.card := Finset.card_map _
  exact ⟨by rw [hv_card]; omega, hmem⟩

private lemma mp_common_data_pid_of_le {k r d : ℕ} {m : Fin k → ℕ}
    {z z' : Fin r → Fin (profileLen m + 1)} {x x' : MultiPerm m}
    {I I' : Finset (Fin (profileLen (augmentProfile m r)))}
    (hI : I.card = d) {y : List ℕ}
    (hy : mpDelPID I (interleaveMP z x).1 = y)
    (hy' : mpDelPID I' (interleaveMP z' x').1 = y)
    (hle : ((Finset.univ.image (delSID I (interleaveMP z x).1)).filter
        fun b : Fin (k + r) ↦ b.val < k).card ≤
      ((Finset.univ.image (delSID I' (interleaveMP z' x').1)).filter
        fun b : Fin (k + r) ↦ b.val < k).card) :
    ∃ δ ≤ d, ∃ v : List ℕ,
      v ∈ mpPIDDescendantsExact δ x.1 ∧ v ∈ mpPIDDescendantsExact δ x'.1 := by
  set a := ((Finset.univ.image (delSID I (interleaveMP z x).1)).filter
    fun b : Fin (k + r) ↦ b.val < k).card
  obtain ⟨hδ, hmem⟩ := mpFilterLt_self_count z x I
  have hmem' : ∀ c < a, c ∈ mpDelPID I' (interleaveMP z' x').1 := fun c hc ↦
    hy'.symm ▸ hy ▸ hmem c hc
  have hx := mpFilterLt_mem_mpPIDDescendantsExact z x I (le_rfl : a ≤ a) hmem
  have hx' := mpFilterLt_mem_mpPIDDescendantsExact z' x' I' hle hmem'
  rw [hy] at hδ hx
  rw [hy'] at hx'
  exact ⟨profileLen m - (y.filter fun c ↦ decide (c < a)).length, hδ.trans_eq hI,
    y.filter fun c ↦ decide (c < a), hx, hx'⟩

/-- **Common PID Output Induces Common Data Subsequence** (`mp:lem:common-data-pid`):
if $\mathrm{Int}^{\boldsymbol m}_z(x)$ and $\mathrm{Int}^{\boldsymbol m}_{z'}(x')$ share a common
$d$-PID descendant $y$, then $x$ and $x'$ share a common exact-$\delta$ multipermutation PID
descendant for some $\delta \le d$. -/
theorem mp_common_data_pid {k r d : ℕ} {m : Fin k → ℕ}
    {z z' : Fin r → Fin (profileLen m + 1)} {x x' : MultiPerm m} {y : List ℕ}
    (hx : y ∈ mpPIDDescendantsExact d (interleaveMP z x).1)
    (hx' : y ∈ mpPIDDescendantsExact d (interleaveMP z' x').1) :
    ∃ δ ≤ d, ∃ v : List ℕ,
      v ∈ mpPIDDescendantsExact δ x.1 ∧ v ∈ mpPIDDescendantsExact δ x'.1 := by
  obtain ⟨I, hI, hy⟩ := mem_mpPIDDescendantsExact_iff.mp hx
  obtain ⟨I', hI', hy'⟩ := mem_mpPIDDescendantsExact_iff.mp hx'
  rcases le_total
      (((Finset.univ.image (delSID I (interleaveMP z x).1)).filter
        fun b : Fin (k + r) ↦ b.val < k).card)
      (((Finset.univ.image (delSID I' (interleaveMP z' x').1)).filter
        fun b : Fin (k + r) ↦ b.val < k).card) with hle | hge
  · exact mp_common_data_pid_of_le hI hy hy' hle
  · obtain ⟨δ, hδ, v, hv', hv⟩ := mp_common_data_pid_of_le hI' hy' hy hge
    exact ⟨δ, hδ, v, hv, hv'⟩

/-- Up-to-$t$ corollary of `mp_common_data_pid`: if $\mathrm{Int}^{\boldsymbol m}_z(x)$ and
$\mathrm{Int}^{\boldsymbol m}_{z'}(x')$ share an up-to-$t$ PID descendant, then $x$ and $x'$ share
an up-to-$t$ PID descendant (`mp:lem:common-data-pid`). -/
theorem mp_common_data_pid_le {k r t : ℕ} {m : Fin k → ℕ}
    {z z' : Fin r → Fin (profileLen m + 1)} {x x' : MultiPerm m} {y : List ℕ}
    (hx : y ∈ mpPIDDescendantsLe t (interleaveMP z x).1)
    (hx' : y ∈ mpPIDDescendantsLe t (interleaveMP z' x').1) :
    ∃ v : List ℕ, v ∈ mpPIDDescendantsLe t x.1 ∧ v ∈ mpPIDDescendantsLe t x'.1 := by
  obtain ⟨d₁, hd₁, hx₁⟩ := mem_mpPIDDescendantsLe_iff.mp hx
  obtain ⟨d₂, hd₂, hx₂⟩ := mem_mpPIDDescendantsLe_iff.mp hx'
  have hl₁ := length_mem_mpPIDDescendantsExact hx₁
  have hl₂ := length_mem_mpPIDDescendantsExact hx₂
  have hd₁_le : d₁ ≤ profileLen (augmentProfile m r) := by
    obtain ⟨I₁, hI₁, _⟩ := mem_mpPIDDescendantsExact_iff.mp hx₁
    exact hI₁ ▸ (Finset.card_le_univ I₁).trans_eq (Fintype.card_fin _)
  have hd₂_le : d₂ ≤ profileLen (augmentProfile m r) := by
    obtain ⟨I₂, hI₂, _⟩ := mem_mpPIDDescendantsExact_iff.mp hx₂
    exact hI₂ ▸ (Finset.card_le_univ I₂).trans_eq (Fintype.card_fin _)
  have hd_eq : d₁ = d₂ := by omega
  subst hd_eq
  obtain ⟨δ, hδ, v, hvx, hvx'⟩ := mp_common_data_pid hx₁ hx₂
  exact ⟨v, mem_mpPIDDescendantsLe_iff.mpr ⟨δ, hδ.trans hd₁, hvx⟩,
    mem_mpPIDDescendantsLe_iff.mpr ⟨δ, hδ.trans hd₁, hvx'⟩⟩

end Papers.arxiv_2609_37578

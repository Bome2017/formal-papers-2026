module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michel Viana Smykalla and Hugo Luiz Mariano,
"Relating forcing relations", arXiv:2605.26896v1 (2026-05-26), https://arxiv.org/abs/2605.26896v1.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2605.26896/README.md.
-/

public import «Papers».arxiv_2605_26896.DenseMorphisms

/-!
# Relating Forcing in Posets via Dense Morphisms

Section 2 (`Relating forcing in posets`, L359–418) of Smykalla and Mariano, *Relating forcing
relations* (`arXiv:2605.26896`, dated 2026-05-26):

1. **Name pushforward and pullback (`iPush`, `iPull`)**:
   recursive pushforward `i_*(ẋ) = {(i_*(ẏ), i(q)) | (ẏ, q) ∈ ẋ}` (`Def i*definition`),
   closure and definability inside any transitive `ZF` model `M` (`IsZFModel.iPush_mem_and_def`),
   and dual name pullback `i^*(ẋ)` with `oneP ⊩ i_*(i^*(ẋ)) = ẋ`.
2. **Preimage generic filters and extension inclusion (`Lemma completemorphismextensions`)**:
   pullback `H = i⁻¹(G)` of an `M`-generic filter `G ⊆ P` along a dense morphism `i : Q → P`
   is `M`-generic over `Q` (`isGenericFilter_preimage`), satisfies `i_*(ẋ)_G = ẋ_H`
   (`nameVal_iPush`), and yields `M[H] ⊆ M[G]` (`genericExtension_preimage_subset`).
3. **Inclusion rigidity for generic filters (`Lemma` L381–388)**:
   if `G` and `H` are `M`-generic filters on `P` with `G ⊆ H`, then `G = H`
   (`eq_of_isGenericFilter_subset`).
4. **Dense-morphism forcing equivalence (`Theo forcinganddensemorphism`)**:
   bijection between `Q`-generic and `P`-generic filters over `M`, equality `M[G] = M[H]` of the
   generic extensions, and syntactic preservation of forcing
   `q ⊩*_Q φ(ẋ) ↔ i(q) ⊩*_P φ(i_*(ẋ))` (`forcingAndDenseMorphism`).

## Source correspondence

- `main.tex` (`arXiv:2605.26896`, Section 2, L359–418):
  - `Def \ref{i*definition}` (L365–368): `iPush`, `isPName_iPush`,
    `IsZFModel.iPush_mem_and_def`.
  - `Lemma \ref{completemorphismextensions}` (L369–379): `isGenericFilter_preimage`,
    `ZFSet.nameVal_iPush`, `genericExtension_preimage_subset`,
    `completeMorphismExtensions`.
  - `Lemma` (L381–388): `eq_of_isGenericFilter_subset`.
  - `Theo \ref{forcinganddensemorphism}` (L390–416): `isGenericFilter_image_up`,
    `eq_image_up_of_isGenericFilter`, `genericExtension_eq_of_denseMorphism`,
    `pNameForces_iPush_iff`, `forcingAndDenseMorphism`.
-/

@[expose] public section

namespace Papers.arxiv_2605_26896

open ZFClass ZFSet Forcing

universe u

open scoped Ordinal
open FirstOrder FirstOrder.Language Ordinal

/-! ### 1. Name Pushforward `i_*` and Pullback `i^*` (`Def i*definition`) -/


/-- Recursive name pushforward `i_*(ẋ) = {(i_*(ẏ), i(q)) | (ẏ, q) ∈ ẋ}` (`Def i*definition`,
L365–368). -/
noncomputable def iPush (i : ZFSet.{u}) : ZFSet.{u} → ZFSet.{u} :=
  WellFounded.fix (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))) fun τ ih ↦
    ZFSet.iUnion fun z : τ ↦ by
      classical
      exact if h : ∃ σ q : ZFSet.{u}, pair σ q = z.1 then
        {pair (ih (Classical.choose h)
          (rank_lt_of_pair_mem ((Classical.choose_spec h).choose_spec ▸ z.2)))
          (zfApp i (Classical.choose_spec h).choose)}
      else ∅

/-- Membership characterization of `iPush`. -/
theorem mem_iPush_iff {i τ w : ZFSet.{u}} :
    w ∈ iPush i τ ↔
      ∃ σ q : ZFSet.{u}, pair σ q ∈ τ ∧ pair (iPush i σ) (zfApp i q) = w := by
  classical
  conv_lhs => rw [iPush, WellFounded.fix_eq]
  simp only [mem_iUnion]
  refine ⟨fun ⟨⟨z, hz⟩, hw⟩ ↦ ?_, fun ⟨σ, q, hmem, hw⟩ ↦ ?_⟩
  · split_ifs at hw with h
    · have hs := Classical.choose_spec h
      exact ⟨Classical.choose h, hs.choose, hs.choose_spec.symm ▸ hz,
        (mem_singleton.mp hw).symm⟩
    · exact (notMem_empty _ hw).elim
  · refine ⟨⟨pair σ q, hmem⟩, ?_⟩
    have hex : ∃ σ' q' : ZFSet.{u}, pair σ' q' = pair σ q := ⟨σ, q, rfl⟩
    simp only [hex, ↓reduceDIte, mem_singleton]
    have hsp := pair_injective (Classical.choose_spec hex).choose_spec
    exact hw.symm.trans (congrArg₂ pair (congrArg (iPush i) hsp.1.symm)
      (congrArg (zfApp i) hsp.2.symm))

/-- `iPush i` maps `qSet`-names to `pSet`-names whenever `ZFSet.IsFunc qSet pSet i`. -/
theorem isPName_iPush {qSet pSet i τ : ZFSet.{u}} (hi : IsFunc qSet pSet i)
    (hτ : IsPName qSet τ) : IsPName pSet (iPush i τ) := by
  induction τ using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
  | h τ ih =>
    rw [isPName_iff] at hτ ⊢
    intro z hz
    obtain ⟨σ, q, hmem, rfl⟩ := mem_iPush_iff.mp hz
    obtain ⟨σ', q', heq, hq', hσ'⟩ := hτ (pair σ q) hmem
    obtain ⟨rfl, rfl⟩ := pair_injective heq
    exact ⟨iPush i σ, zfApp i q, rfl, zfApp_mem_of_isFunc hi hq',
      ih σ (rank_lt_of_pair_mem hmem) hσ'⟩

/-- Recursive name pullback `i^*(τ) = {(i^*(σ), q) | q ∈ qSet ∧ ∃ p ∈ pSet, (σ, p) ∈ τ ∧
i(q) ≤_P p}` used to witness surjectivity of `i_*` up to `1_P ⊩ =`. -/
noncomputable def iPull (qSet pSet leP i : ZFSet.{u}) : ZFSet.{u} → ZFSet.{u} :=
  WellFounded.fix (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))) fun τ ih ↦
    ZFSet.iUnion fun z : τ ↦ by
      classical
      exact if h : ∃ σ p : ZFSet.{u}, p ∈ pSet ∧ pair σ p = z.1 then
        ZFSet.iUnion fun q : qSet ↦
          if pair (zfApp i q.1) (Classical.choose_spec h).choose ∈ leP then
            {pair (ih (Classical.choose h)
              (rank_lt_of_pair_mem ((Classical.choose_spec h).choose_spec.2 ▸ z.2))) q.1}
          else ∅
      else ∅

/-- Membership characterization of `iPull`. -/
theorem mem_iPull_iff {qSet pSet leP i τ w : ZFSet.{u}} :
    w ∈ iPull qSet pSet leP i τ ↔
      ∃ σ p q : ZFSet.{u}, p ∈ pSet ∧ q ∈ qSet ∧ pair σ p ∈ τ ∧
        pair (zfApp i q) p ∈ leP ∧ pair (iPull qSet pSet leP i σ) q = w := by
  classical
  conv_lhs => rw [iPull, WellFounded.fix_eq]
  simp only [mem_iUnion]
  refine ⟨fun ⟨⟨z, hz⟩, hw⟩ ↦ ?_, fun ⟨σ, p, q, hp, hq, hmem, hle, hw⟩ ↦ ?_⟩
  · split_ifs at hw with h
    · obtain ⟨⟨q, hq⟩, hqw⟩ := mem_iUnion.mp hw
      split_ifs at hqw with hle
      · have hs := Classical.choose_spec h
        exact ⟨Classical.choose h, hs.choose, q, hs.choose_spec.1, hq,
          hs.choose_spec.2.symm ▸ hz, hle, (mem_singleton.mp hqw).symm⟩
      · exact (notMem_empty _ hqw).elim
    · exact (notMem_empty _ hw).elim
  · refine ⟨⟨pair σ p, hmem⟩, ?_⟩
    have hex : ∃ σ' p' : ZFSet.{u}, p' ∈ pSet ∧ pair σ' p' = pair σ p := ⟨σ, p, hp, rfl⟩
    simp only [hex, ↓reduceDIte, mem_iUnion]
    have hsp := pair_injective (Classical.choose_spec hex).choose_spec.2
    refine ⟨⟨q, hq⟩, ?_⟩
    have hle' : pair (zfApp i q) (Classical.choose_spec hex).choose ∈ leP := hsp.2.symm ▸ hle
    simp only [hle', ↓reduceIte, mem_singleton]
    change w = pair (iPull qSet pSet leP i (Classical.choose hex)) q
    rw [hsp.1, hw]

/-- `iPull qSet pSet leP i τ` is always a `qSet`-name. -/
theorem isPName_iPull (qSet pSet leP i τ : ZFSet.{u}) :
    IsPName qSet (iPull qSet pSet leP i τ) := by
  induction τ using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
  | h τ ih =>
    rw [isPName_iff]
    intro z hz
    obtain ⟨σ, _, q, _, hq, hmem, _, rfl⟩ := mem_iPull_iff.mp hz
    exact ⟨iPull qSet pSet leP i σ, q, rfl, hq, ih σ (rank_lt_of_pair_mem hmem)⟩



section PushPullDefinability

/-- Internal membership and definability of `iPush i τ` inside any transitive ZF model
`M` containing a partial-function graph `i`. -/
theorem IsZFModel.iPush_mem_and_def {M : ZFClass.{u}} (hM : M.IsZFModel)
    {i : ZFSet.{u}} (hiM : i ∈ M) (hiP : ZFSet.IsZFPartialFunc i) :
    (∀ τ ∈ M, iPush i τ ∈ M) ∧
    IsDef M 2 (fun xs ↦ (xs 1).1 = iPush i (xs 0).1) := by
  let htr := hM.isTransitiveClass
  let hrud := hM.isRudimentaryClosed
  let rRan := insert (∅ : ZFSet.{u}) i.sUnion.sUnion
  have hrRanM : rRan ∈ M :=
    hrud.insert_mem hrud.empty_mem (hrud.sUnion_mem (hrud.sUnion_mem hiM))
  have hQ_iff : ∀ σ q σ' w : ZFSet.{u},
      w = ZFSet.pair σ' (ZFSet.zfApp i q) ↔
        ∃ r ∈ rRan, ((ZFSet.pair q r ∈ i) ∨
          (r = ∅ ∧ ∀ r' ∈ i.sUnion.sUnion, ZFSet.pair q r' ∉ i)) ∧ w = ZFSet.pair σ' r := by
    intro σ q σ' w
    constructor
    · rintro rfl
      by_cases hex : ∃ r, ZFSet.pair q r ∈ i
      · obtain ⟨r, hr⟩ := hex
        have happ : ZFSet.zfApp i q = r := ZFSet.zfApp_eq_of_pair_mem hiP hr
        exact ⟨r, ZFSet.mem_insert_of_mem _ (ZFSet.right_mem_sUnion_sUnion hr), .inl hr,
          by rw [happ]⟩
      · have happ : ZFSet.zfApp i q = ∅ := by
          classical
          simp only [ZFSet.zfApp, hex, ↓reduceDIte]
        exact ⟨∅, ZFSet.mem_insert _ _, .inr ⟨rfl, fun r' _ h' ↦ hex ⟨r', h'⟩⟩,
          by rw [happ]⟩
    · rintro ⟨r, _, hcase, rfl⟩
      rcases hcase with hr | ⟨rfl, hno⟩
      · rw [ZFSet.zfApp_eq_of_pair_mem hiP hr]
      · have hex : ¬ ∃ r', ZFSet.pair q r' ∈ i := fun ⟨r', h'⟩ ↦
          hno r' (ZFSet.right_mem_sUnion_sUnion h') h'
        classical
        simp only [ZFSet.zfApp, hex, ↓reduceDIte]
  let Q : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop := fun u g w ↦
    ∃ σ q σ' : ZFSet.{u}, ZFSet.pair σ q ∈ u ∧ ZFSet.pair σ σ' ∈ g ∧
      ∃ r ∈ rRan, ((ZFSet.pair q r ∈ i) ∨
        (r = ∅ ∧ ∀ r' ∈ i.sUnion.sUnion, ZFSet.pair q r' ∉ i)) ∧ w = ZFSet.pair σ' r
  have hdPair := zfDef_isPair.toIsDef hM
  have hdPM := zfDef_pairMem.toIsDef hM
  have hiuM : i.sUnion.sUnion ∈ M := hrud.sUnion_mem (hrud.sUnion_mem hiM)
  have hQdef : IsDef M 3 fun xs ↦ Q (xs 0).1 (xs 1).1 (xs 2).1 :=
    IsDef.congr (fun xs ↦ by
      simp only [Q, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      constructor
      · rintro ⟨σ, q, σ', hσq, hpair, r, hr, hcase, hw⟩
        exact ⟨⟨σ, pair_left_mem_of_isTransitive htr (htr.mem_of_mem (xs 0).2 hσq)⟩,
          ⟨q, pair_right_mem_of_isTransitive htr (htr.mem_of_mem (xs 0).2 hσq)⟩,
          ⟨σ', pair_right_mem_of_isTransitive htr (htr.mem_of_mem (xs 1).2 hpair)⟩,
          hσq, hpair, ⟨r, htr.mem_of_mem hrRanM hr⟩, hr,
          hcase.elim .inl (fun ⟨hr0, hno⟩ ↦ .inr ⟨hr0, fun r' hr' ↦ hno r'.1 hr'⟩), hw⟩
      · rintro ⟨σ, q, σ', hσq, hpair, r, hr, hcase, hw⟩
        exact ⟨σ.1, q.1, σ'.1, hσq, hpair, r.1, hr,
          hcase.elim .inl (fun ⟨hr0, hno⟩ ↦
            .inr ⟨hr0, fun r' hr' ↦ hno ⟨r', htr.mem_of_mem hiuM hr'⟩ hr'⟩), hw⟩) <|
    IsDef.ex (IsDef.ex (IsDef.ex <|
      (hdPM.relabel ![2, 1, 3]).and <|
      (hdPM.relabel ![2, 0, 4]).and <|
      IsDef.ex ((IsDef.of_mem_const 0 ⟨rRan, hrRanM⟩).and <|
        ((isDef_pairMem_const hM ⟨i, hiM⟩ 2 0).or
          ((IsDef.of_const_eq 0 ⟨∅, hrud.empty_mem⟩).and
            (IsDef.all ((IsDef.of_mem_const 0 ⟨i.sUnion.sUnion, hiuM⟩).imp
              (isDef_pairMem_const hM ⟨i, hiM⟩ 3 0).not)))).and
        (hdPair.relabel ![1, 0, 6]))))
  let B : ZFSet.{u} → ZFSet.{u} := fun g ↦ g.sUnion.sUnion.prod rRan
  have hBmem : ∀ g ∈ M, B g ∈ M := fun g hg ↦
    hrud.prod_mem (hrud.sUnion_mem (hrud.sUnion_mem hg)) hrRanM
  let step : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} := fun u g ↦ (B g).sep (Q u g)
  have hbound : ∀ u g w, Q u g w → w ∈ B g := fun _ _ _ ⟨_, _, _, _, hpair, _, hr, _, hw⟩ ↦
    hw ▸ ZFSet.pair_mem_prod.mpr ⟨ZFSet.right_mem_sUnion_sUnion hpair, hr⟩
  have hrecEq : ∀ τ : ZFSet.{u}, wfRecStep step τ = iPush i τ := fun τ ↦ by
    induction τ using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
    | h τ ih =>
      rw [wfRecStep_eq]; ext w; rw [mem_iPush_iff]
      simp only [step, Q, B, ZFSet.mem_sep]
      constructor
      · rintro ⟨_, σ, q, σ', hσq, hpair, r, hr, hcase, hw⟩
        obtain ⟨⟨y, _⟩, heq⟩ := ZFSet.mem_iUnion.mp hpair
        obtain ⟨h1, h2⟩ := ZFSet.pair_injective (ZFSet.mem_singleton.mp heq)
        have hy_eq : wfRecStep step y = iPush i y :=
          ih y (ZFSet.rank_lt_of_pair_mem (h1 ▸ hσq))
        have hσ'eq : σ' = iPush i σ := by
          change σ' = wfRecStep step y at h2
          rw [h2, hy_eq, h1]
        exact ⟨σ, q, hσq, by
          rw [← hσ'eq]
          exact ((hQ_iff σ q σ' w).mpr ⟨r, hr, hcase, hw⟩).symm⟩
      · rintro ⟨σ, q, hσq, rfl⟩
        have hσtc : σ ∈ τ.transitiveClosure :=
          (ZFSet.isTransitive_transitiveClosure τ).mem_trans (ZFSet.mem_singleton.mpr rfl) <|
            (ZFSet.isTransitive_transitiveClosure τ).mem_trans (ZFSet.mem_insert _ _)
              (ZFSet.subset_transitiveClosure τ hσq)
        have hpair : ZFSet.pair σ (iPush i σ) ∈ ZFSet.iUnion
            (fun y : τ.transitiveClosure ↦ {ZFSet.pair y.1 (wfRecStep step y.1)}) :=
          ZFSet.mem_iUnion.mpr ⟨⟨σ, hσtc⟩,
            ZFSet.mem_singleton.mpr (by rw [ih σ (ZFSet.rank_lt_of_pair_mem hσq)])⟩
        obtain ⟨r, hr, hcase, hw'⟩ := (hQ_iff σ q (iPush i σ)
          (ZFSet.pair (iPush i σ) (ZFSet.zfApp i q))).mp rfl
        exact ⟨hbound _ _ _ ⟨σ, q, iPush i σ, hσq, hpair, r, hr, hcase, hw'⟩,
          σ, q, iPush i σ, hσq, hpair, r, hr, hcase, hw'⟩
  have hstepMem : ∀ u ∈ M, ∀ g ∈ M, step u g ∈ M := fun u hu g hg ↦
    ((hQdef.fix ⟨u, hu⟩).fix ⟨g, hg⟩).sep_mem htr hM.satisfiesComprehension (hBmem g hg)
  have hstepDef : IsDef M 3 fun xs ↦ (xs 2).1 = step (xs 0).1 (xs 1).1 :=
    ((htr.isDef_eq_of_mem_iff
      (f := fun ps : Fin 2 → M ↦ (B (ps 1).1).sep (Q (ps 0).1 (ps 1).1))
      (fun ps ↦ hstepMem _ (ps 0).2 _ (ps 1).2)
      (Q := fun ps z ↦ Q (ps 0).1 (ps 1).1 z)
      (hQdef.relabel ![1, 2, 0])
      (fun _ _ ↦ ⟨fun h ↦ (ZFSet.mem_sep.mp h).2,
        fun h ↦ ZFSet.mem_sep.mpr ⟨hbound _ _ _ h, h⟩⟩)).relabel ![2, 0, 1])
  obtain ⟨hmem, hdef⟩ := hM.wfRecStep_mem_and_def hstepMem hstepDef
  exact ⟨fun τ hτ ↦ hrecEq τ ▸ hmem τ hτ, hdef.congr fun _ ↦ by rw [hrecEq]⟩

/-- Internal membership and definability of `iPull qSet pSet leP i τ` inside any
transitive ZF model `M` containing `qSet, pSet, leP, i` with `IsFunc qSet pSet i`. -/
theorem IsZFModel.iPull_mem_and_def {M : ZFClass.{u}} (hM : M.IsZFModel)
    {qSet pSet leP i : ZFSet.{u}} (hqM : qSet ∈ M) (hpM : pSet ∈ M) (hlePM : leP ∈ M)
    (hiM : i ∈ M) (hi : ZFSet.IsFunc qSet pSet i) :
    (∀ τ ∈ M, iPull qSet pSet leP i τ ∈ M) ∧
    IsDef M 2 (fun xs ↦ (xs 1).1 = iPull qSet pSet leP i (xs 0).1) := by
  let htr := hM.isTransitiveClass
  let hrud := hM.isRudimentaryClosed
  have hip := hi.isZFPartialFunc
  let Q : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop := fun u g w ↦
    ∃ σ p q σ' r : ZFSet.{u}, p ∈ pSet ∧ q ∈ qSet ∧ ZFSet.pair σ p ∈ u ∧
      ZFSet.pair σ σ' ∈ g ∧ ZFSet.pair q r ∈ i ∧ ZFSet.pair r p ∈ leP ∧ w = ZFSet.pair σ' q
  have hdPair := zfDef_isPair.toIsDef hM
  have hdPM := zfDef_pairMem.toIsDef hM
  have hQdef : IsDef M 3 fun xs ↦ Q (xs 0).1 (xs 1).1 (xs 2).1 :=
    IsDef.congr (fun xs ↦ by
      simp only [Q, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      constructor
      · rintro ⟨σ, p, q, σ', r, hp, hq, hσp, hpair, hqr, hrp, hw⟩
        exact ⟨⟨σ, pair_left_mem_of_isTransitive htr (htr.mem_of_mem (xs 0).2 hσp)⟩,
          ⟨p, htr.mem_of_mem hpM hp⟩, ⟨q, htr.mem_of_mem hqM hq⟩,
          ⟨σ', pair_right_mem_of_isTransitive htr (htr.mem_of_mem (xs 1).2 hpair)⟩,
          ⟨r, pair_right_mem_of_isTransitive htr (htr.mem_of_mem hiM hqr)⟩,
          hp, hq, hσp, hpair, hqr, hrp, hw⟩
      · rintro ⟨σ, p, q, σ', r, hp, hq, hσp, hpair, hqr, hrp, hw⟩
        exact ⟨σ.1, p.1, q.1, σ'.1, r.1, hp, hq, hσp, hpair, hqr, hrp, hw⟩) <|
    IsDef.ex (IsDef.ex (IsDef.ex (IsDef.ex (IsDef.ex <|
      (IsDef.of_mem_const 3 ⟨pSet, hpM⟩).and <|
      (IsDef.of_mem_const 2 ⟨qSet, hqM⟩).and <|
      (hdPM.relabel ![4, 3, 5]).and <|
      (hdPM.relabel ![4, 1, 6]).and <|
      (isDef_pairMem_const hM ⟨i, hiM⟩ 2 0).and <|
      (isDef_pairMem_const hM ⟨leP, hlePM⟩ 0 3).and <|
      (hdPair.relabel ![1, 2, 7])))))
  let B : ZFSet.{u} → ZFSet.{u} := fun g ↦ g.sUnion.sUnion.prod qSet
  have hBmem : ∀ g ∈ M, B g ∈ M := fun g hg ↦
    hrud.prod_mem (hrud.sUnion_mem (hrud.sUnion_mem hg)) hqM
  let step : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} := fun u g ↦ (B g).sep (Q u g)
  have hbound : ∀ u g w, Q u g w → w ∈ B g := fun _ _ _ ⟨_, _, _, _, _, _, hq, _, hpair, _, _, hw⟩ ↦
    hw ▸ ZFSet.pair_mem_prod.mpr ⟨ZFSet.right_mem_sUnion_sUnion hpair, hq⟩
  have hrecEq : ∀ τ : ZFSet.{u}, wfRecStep step τ = iPull qSet pSet leP i τ := fun τ ↦ by
    induction τ using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
    | h τ ih =>
      rw [wfRecStep_eq]; ext w; rw [mem_iPull_iff]
      simp only [step, Q, B, ZFSet.mem_sep]
      constructor
      · rintro ⟨_, σ, p, q, σ', r, hp, hq, hσp, hpair, hqr, hrp, rfl⟩
        obtain ⟨⟨y, _⟩, heq⟩ := ZFSet.mem_iUnion.mp hpair
        obtain ⟨h1, h2⟩ := ZFSet.pair_injective (ZFSet.mem_singleton.mp heq)
        have hy_eq : wfRecStep step y = iPull qSet pSet leP i y :=
          ih y (ZFSet.rank_lt_of_pair_mem (h1 ▸ hσp))
        have hσ'eq : σ' = iPull qSet pSet leP i σ := by
          change σ' = wfRecStep step y at h2
          rw [h2, hy_eq, h1]
        have hr_eq : r = ZFSet.zfApp i q := (ZFSet.zfApp_eq_of_pair_mem hip hqr).symm
        exact ⟨σ, p, q, hp, hq, hσp, hr_eq ▸ hrp, by rw [hσ'eq]⟩
      · rintro ⟨σ, p, q, hp, hq, hσp, hle, rfl⟩
        have hσtc : σ ∈ τ.transitiveClosure :=
          (ZFSet.isTransitive_transitiveClosure τ).mem_trans (ZFSet.mem_singleton.mpr rfl) <|
            (ZFSet.isTransitive_transitiveClosure τ).mem_trans (ZFSet.mem_insert _ _)
              (ZFSet.subset_transitiveClosure τ hσp)
        have hpair : ZFSet.pair σ (iPull qSet pSet leP i σ) ∈ ZFSet.iUnion
            (fun y : τ.transitiveClosure ↦ {ZFSet.pair y.1 (wfRecStep step y.1)}) :=
          ZFSet.mem_iUnion.mpr ⟨⟨σ, hσtc⟩,
            ZFSet.mem_singleton.mpr (by rw [ih σ (ZFSet.rank_lt_of_pair_mem hσp)])⟩
        have hqr : ZFSet.pair q (ZFSet.zfApp i q) ∈ i :=
          ZFSet.pair_zfApp_mem ((ZFSet.isFunc_iff_partialFunc.mp hi).2.1.symm ▸ hq)
        exact ⟨ZFSet.pair_mem_prod.mpr ⟨ZFSet.right_mem_sUnion_sUnion hpair, hq⟩,
          σ, p, q, iPull qSet pSet leP i σ, ZFSet.zfApp i q, hp, hq, hσp, hpair,
          hqr, hle, rfl⟩
  have hstepMem : ∀ u ∈ M, ∀ g ∈ M, step u g ∈ M := fun u hu g hg ↦
    ((hQdef.fix ⟨u, hu⟩).fix ⟨g, hg⟩).sep_mem htr hM.satisfiesComprehension (hBmem g hg)
  have hstepDef : IsDef M 3 fun xs ↦ (xs 2).1 = step (xs 0).1 (xs 1).1 :=
    ((htr.isDef_eq_of_mem_iff
      (f := fun ps : Fin 2 → M ↦ (B (ps 1).1).sep (Q (ps 0).1 (ps 1).1))
      (fun ps ↦ hstepMem _ (ps 0).2 _ (ps 1).2)
      (Q := fun ps z ↦ Q (ps 0).1 (ps 1).1 z)
      (hQdef.relabel ![1, 2, 0])
      (fun _ _ ↦ ⟨fun h ↦ (ZFSet.mem_sep.mp h).2,
        fun h ↦ ZFSet.mem_sep.mpr ⟨hbound _ _ _ h, h⟩⟩)).relabel ![2, 0, 1])
  obtain ⟨hmem, hdef⟩ := hM.wfRecStep_mem_and_def hstepMem hstepDef
  exact ⟨fun τ hτ ↦ hrecEq τ ▸ hmem τ hτ, hdef.congr fun _ ↦ by rw [hrecEq]⟩

end PushPullDefinability


/-! ### 2. `Lemma completemorphismextensions` and Generic-Filter Rigidity (`L369–388`) -/


section DenseExtensions

/-- **Lemma `completemorphismextensions` (1)** (`L369–372`): the preimage `i⁻¹(G)` of an
`M`-generic filter `G ⊆ pSet` along a dense morphism `i : qSet → pSet` in `M` is `M`-generic
over `qSet`. -/
theorem isGenericFilter_preimage {M : ZFClass.{u}} (hM : M.IsZFModel)
    {qSet leQ oneQ pSet leP oneP i : ZFSet.{u}}
    (hqM : qSet ∈ M) (hleQM : leQ ∈ M) (hpM : pSet ∈ M) (hlePM : leP ∈ M) (hiM : i ∈ M)
    (hQ : ZFSet.IsZFForcingPoset qSet leQ oneQ) (hP : ZFSet.IsZFForcingPoset pSet leP oneP)
    (hi : IsZFDenseMorphism qSet leQ oneQ pSet leP oneP i)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leP oneP G) :
    M.IsGenericFilter qSet leQ oneQ {q : ZFSet.{u} | q ∈ qSet ∧ ZFSet.zfApp i q ∈ G} := by
  let H : Set ZFSet.{u} := {q : ZFSet.{u} | q ∈ qSet ∧ ZFSet.zfApp i q ∈ G}
  refine ⟨fun q hq ↦ hq.1, ⟨hQ.1, hi.2.1.symm ▸ hG.2.1⟩, fun q hq q' hq' hle ↦ ?_,
    fun q₁ hq₁ q₂ hq₂ ↦ ?_, fun D hDM hDsub hDdense ↦ ?_⟩
  · refine ⟨hq', hG.2.2.1 (ZFSet.zfApp i q) hq.2 (ZFSet.zfApp i q')
      (zfApp_mem_of_isFunc hi.1 hq') (hi.2.2.1 q' hq' q hq.1 hle)⟩
  · have hq₁M : q₁ ∈ M := hM.isTransitiveClass.mem_of_mem hqM hq₁.1
    have hq₂M : q₂ ∈ M := hM.isTransitiveClass.mem_of_mem hqM hq₂.1
    have hi₁M : ZFSet.zfApp i q₁ ∈ M := hM.zfApp_mem hiM
    have hi₂M : ZFSet.zfApp i q₂ ∈ M := hM.zfApp_mem hiM
    let D := pSet.sep fun p ↦
      (∃ s ∈ qSet, ZFSet.pair s q₁ ∈ leQ ∧ ZFSet.pair s q₂ ∈ leQ ∧
        ZFSet.pair p (ZFSet.zfApp i s) ∈ leP) ∨
      ¬ IsZFCompat pSet leP p (ZFSet.zfApp i q₁) ∨
      ¬ IsZFCompat pSet leP p (ZFSet.zfApp i q₂)
    have hdCompat : IsDef M 2 fun xs ↦ IsZFCompat pSet leP (xs 0).1 (xs 1).1 :=
      (IsDef.ex ((IsDef.of_mem_const 0 ⟨pSet, hpM⟩).and <|
        (isDef_pairMem_const hM ⟨leP, hlePM⟩ 0 1).and
          (isDef_pairMem_const hM ⟨leP, hlePM⟩ 0 2))).congr fun _ ↦
        ⟨fun ⟨r, hr, h1, h2⟩ ↦ ⟨⟨r, hM.isTransitiveClass.mem_of_mem hpM hr⟩, hr, h1, h2⟩,
         fun ⟨r, hr, h1, h2⟩ ↦ ⟨r.1, hr, h1, h2⟩⟩
    have hdWitness : IsDef M 1 fun xs ↦
        ∃ s ∈ qSet, ZFSet.pair s q₁ ∈ leQ ∧ ZFSet.pair s q₂ ∈ leQ ∧
          ZFSet.pair (xs 0).1 (ZFSet.zfApp i s) ∈ leP :=
      (IsDef.ex ((IsDef.of_mem_const 0 ⟨qSet, hqM⟩).and <|
        ((isDef_pairMem_fixedRight hM ⟨leQ, hleQM⟩ ⟨q₁, hq₁M⟩).relabel ![0]).and <|
        ((isDef_pairMem_fixedRight hM ⟨leQ, hleQM⟩ ⟨q₂, hq₂M⟩).relabel ![0]).and <|
        IsDef.ex ((IsDef.of_mem_const 0 ⟨pSet, hpM⟩).and <|
          (isDef_pairMem_const hM ⟨i, hiM⟩ 1 0).and
          (isDef_pairMem_const hM ⟨leP, hlePM⟩ 2 0)))).congr fun xs ↦ by
        constructor
        · rintro ⟨s, hs, h1, h2, h3⟩
          have hisP := zfApp_mem_of_isFunc hi.1 hs
          exact ⟨⟨s, hM.isTransitiveClass.mem_of_mem hqM hs⟩, hs, h1, h2,
            ⟨ZFSet.zfApp i s, hM.isTransitiveClass.mem_of_mem hpM hisP⟩, hisP,
            ZFSet.pair_zfApp_mem ((ZFSet.isFunc_iff_partialFunc.mp hi.1).2.1.symm ▸ hs), h3⟩
        · rintro ⟨s, hs, h1, h2, r, _, hsr, h3⟩
          have hr_eq : r.1 = ZFSet.zfApp i s.1 :=
            (ZFSet.zfApp_eq_of_pair_mem hi.1.isZFPartialFunc hsr).symm
          exact ⟨s.1, hs, h1, h2, hr_eq ▸ h3⟩
    have hDM : D ∈ M :=
      (hdWitness.or <|
        ((hdCompat.relabel ![0, 1]).fixRight ![⟨ZFSet.zfApp i q₁, hi₁M⟩] |>.not.congr fun _ ↦
          iff_of_eq (by simp [Fin.addCases])).or
        ((hdCompat.relabel ![0, 1]).fixRight ![⟨ZFSet.zfApp i q₂, hi₂M⟩] |>.not.congr fun _ ↦
          iff_of_eq (by simp [Fin.addCases]))).sep_mem
        hM.isTransitiveClass hM.satisfiesComprehension hpM
    have hDdense : ∀ p ∈ pSet, ∃ d ∈ D, ZFSet.pair d p ∈ leP := fun p hp ↦ by
      by_cases hc1 : IsZFCompat pSet leP p (ZFSet.zfApp i q₁)
      · obtain ⟨p₁, hp₁, hp₁p, hp₁i₁⟩ := hc1
        by_cases hc2 : IsZFCompat pSet leP p₁ (ZFSet.zfApp i q₂)
        · obtain ⟨p₂, hp₂, hp₂p₁, hp₂i₂⟩ := hc2
          obtain ⟨a, ha, hai⟩ := hi.2.2.2.2 p₂ hp₂
          have haq₁ : IsZFCompat pSet leP (ZFSet.zfApp i a) (ZFSet.zfApp i q₁) :=
            ⟨ZFSet.zfApp i a, zfApp_mem_of_isFunc hi.1 ha,
              hP.2.2.1 _ (zfApp_mem_of_isFunc hi.1 ha),
              hP.2.2.2.1 _ (zfApp_mem_of_isFunc hi.1 ha) _ hp₂ _
                (zfApp_mem_of_isFunc hi.1 hq₁.1) hai
                (hP.2.2.2.1 _ hp₂ _ hp₁ _ (zfApp_mem_of_isFunc hi.1 hq₁.1) hp₂p₁ hp₁i₁)⟩
          obtain ⟨b, hb, hba, hbq₁⟩ := (hi.compat ha hq₁.1).mp haq₁
          have hbq₂ : IsZFCompat pSet leP (ZFSet.zfApp i b) (ZFSet.zfApp i q₂) :=
            ⟨ZFSet.zfApp i b, zfApp_mem_of_isFunc hi.1 hb,
              hP.2.2.1 _ (zfApp_mem_of_isFunc hi.1 hb),
              hP.2.2.2.1 _ (zfApp_mem_of_isFunc hi.1 hb) _ hp₂ _
                (zfApp_mem_of_isFunc hi.1 hq₂.1)
                (hP.2.2.2.1 _ (zfApp_mem_of_isFunc hi.1 hb) _ (zfApp_mem_of_isFunc hi.1 ha) _ hp₂
                  (hi.2.2.1 a ha b hb hba) hai)
                hp₂i₂⟩
          obtain ⟨s, hs, hsb, hsq₂⟩ := (hi.compat hb hq₂.1).mp hbq₂
          have hsq₁ : ZFSet.pair s q₁ ∈ leQ := hQ.2.2.2.1 s hs b hb q₁ hq₁.1 hsb hbq₁
          have hsp : ZFSet.pair (ZFSet.zfApp i s) p ∈ leP :=
            hP.2.2.2.1 _ (zfApp_mem_of_isFunc hi.1 hs) _ hp₁ _ hp
              (hP.2.2.2.1 _ (zfApp_mem_of_isFunc hi.1 hs) _ hp₂ _ hp₁
                (hP.2.2.2.1 _ (zfApp_mem_of_isFunc hi.1 hs) _ (zfApp_mem_of_isFunc hi.1 ha) _ hp₂
                  (hP.2.2.2.1 _ (zfApp_mem_of_isFunc hi.1 hs) _ (zfApp_mem_of_isFunc hi.1 hb) _
                    (zfApp_mem_of_isFunc hi.1 ha) (hi.2.2.1 b hb s hs hsb)
                    (hi.2.2.1 a ha b hb hba)) hai) hp₂p₁) hp₁p
          exact ⟨ZFSet.zfApp i s, ZFSet.mem_sep.mpr ⟨zfApp_mem_of_isFunc hi.1 hs,
            .inl ⟨s, hs, hsq₁, hsq₂, hP.2.2.1 _ (zfApp_mem_of_isFunc hi.1 hs)⟩⟩, hsp⟩
        · exact ⟨p₁, ZFSet.mem_sep.mpr ⟨hp₁, .inr (.inr hc2)⟩, hp₁p⟩
      · exact ⟨p, ZFSet.mem_sep.mpr ⟨hp, .inr (.inl hc1)⟩, hP.2.2.1 p hp⟩
    obtain ⟨d, hdG, hdD⟩ := hG.2.2.2.2 D hDM ZFSet.sep_subset hDdense
    obtain ⟨hdP, hcase⟩ := ZFSet.mem_sep.mp hdD
    rcases hcase with ⟨s, hs, hsq₁, hsq₂, hds⟩ | hc1 | hc2
    · exact ⟨s, ⟨hs, hG.2.2.1 d hdG _ (zfApp_mem_of_isFunc hi.1 hs) hds⟩, hsq₁, hsq₂⟩
    · obtain ⟨r, hrG, hrd, hrq₁⟩ := hG.2.2.2.1 d hdG (ZFSet.zfApp i q₁) hq₁.2
      exact (hc1 ⟨r, hG.1 r hrG, hrd, hrq₁⟩).elim
    · obtain ⟨r, hrG, hrd, hrq₂⟩ := hG.2.2.2.1 d hdG (ZFSet.zfApp i q₂) hq₂.2
      exact (hc2 ⟨r, hG.1 r hrG, hrd, hrq₂⟩).elim
  · have hdE : IsDef M 1 fun xs ↦
        ∃ d ∈ D, ZFSet.pair (xs 0).1 (ZFSet.zfApp i d) ∈ leP :=
      (IsDef.ex ((IsDef.of_mem_const 0 ⟨D, hDM⟩).and <|
        IsDef.ex ((IsDef.of_mem_const 0 ⟨pSet, hpM⟩).and <|
          (isDef_pairMem_const hM ⟨i, hiM⟩ 1 0).and
          (isDef_pairMem_const hM ⟨leP, hlePM⟩ 2 0)))).congr fun xs ↦ by
        constructor
        · rintro ⟨d, hd, hle⟩
          have hidP := zfApp_mem_of_isFunc hi.1 (hDsub hd)
          exact ⟨⟨d, hM.isTransitiveClass.mem_of_mem hDM hd⟩, hd,
            ⟨ZFSet.zfApp i d, hM.isTransitiveClass.mem_of_mem hpM hidP⟩, hidP,
            ZFSet.pair_zfApp_mem ((ZFSet.isFunc_iff_partialFunc.mp hi.1).2.1.symm ▸ (hDsub hd)),
            hle⟩
        · rintro ⟨d, hd, r, _, hdr, hle⟩
          have hr_eq : r.1 = ZFSet.zfApp i d.1 :=
            (ZFSet.zfApp_eq_of_pair_mem hi.1.isZFPartialFunc hdr).symm
          exact ⟨d.1, hd, hr_eq ▸ hle⟩
    let E := pSet.sep fun p ↦ ∃ d ∈ D, ZFSet.pair p (ZFSet.zfApp i d) ∈ leP
    have hEM : E ∈ M := hdE.sep_mem hM.isTransitiveClass hM.satisfiesComprehension hpM
    have hEdense : ∀ p ∈ pSet, ∃ e ∈ E, ZFSet.pair e p ∈ leP := fun p hp ↦ by
      obtain ⟨q, hq, hqp⟩ := hi.2.2.2.2 p hp
      obtain ⟨d, hdD, hdq⟩ := hDdense q hq
      exact ⟨ZFSet.zfApp i d, ZFSet.mem_sep.mpr
        ⟨zfApp_mem_of_isFunc hi.1 (hDsub hdD), d, hdD,
          hP.2.2.1 _ (zfApp_mem_of_isFunc hi.1 (hDsub hdD))⟩,
        hP.2.2.2.1 _ (zfApp_mem_of_isFunc hi.1 (hDsub hdD)) _
          (zfApp_mem_of_isFunc hi.1 hq) _ hp (hi.2.2.1 q hq d (hDsub hdD) hdq) hqp⟩
    obtain ⟨p, hpG, hpE⟩ := hG.2.2.2.2 E hEM ZFSet.sep_subset hEdense
    obtain ⟨_, d, hdD, hpd⟩ := ZFSet.mem_sep.mp hpE
    exact ⟨d, ⟨hDsub hdD, hG.2.2.1 p hpG _ (zfApp_mem_of_isFunc hi.1 (hDsub hdD)) hpd⟩, hdD⟩

/-- **Lemma `completemorphismextensions` (2)** (`L373`): `val_G (i_* τ) = val_{i⁻¹(G)} τ` for all
`qSet`-names `τ`. -/
theorem nameVal_iPush {qSet i : ZFSet.{u}} {G : Set ZFSet.{u}}
    {τ : ZFSet.{u}} (hτ : IsPName qSet τ) :
    ZFSet.nameVal G (iPush i τ) =
      ZFSet.nameVal {q : ZFSet.{u} | q ∈ qSet ∧ ZFSet.zfApp i q ∈ G} τ := by
  induction τ using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
  | h τ ih =>
    rw [isPName_iff] at hτ
    ext y
    rw [ZFSet.mem_nameVal_iff, ZFSet.mem_nameVal_iff]
    constructor
    · rintro ⟨σ', r, hrG, hmem, rfl⟩
      obtain ⟨σ, q, hσq, heq⟩ := mem_iPush_iff.mp hmem
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective heq
      obtain ⟨_, _, heq', hq, hσ⟩ := hτ (ZFSet.pair σ q) hσq
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective heq'
      exact ⟨σ, q, ⟨hq, hrG⟩, hσq, (ih σ (ZFSet.rank_lt_of_pair_mem hσq) hσ).symm⟩
    · rintro ⟨σ, q, ⟨_, hqG⟩, hσq, rfl⟩
      obtain ⟨_, _, heq', _, hσ⟩ := hτ (ZFSet.pair σ q) hσq
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective heq'
      exact ⟨iPush i σ, ZFSet.zfApp i q, hqG,
        mem_iPush_iff.mpr ⟨σ, q, hσq, rfl⟩,
        ih σ (ZFSet.rank_lt_of_pair_mem hσq) hσ⟩

/-- **Lemma `completemorphismextensions` (3)** (`L374`): `M[i⁻¹(G)] ⊆ M[G]`. -/
theorem genericExtension_preimage_subset {M : ZFClass.{u}} (hM : M.IsZFModel)
    {qSet i : ZFSet.{u}} (hqM : qSet ∈ M) (hiM : i ∈ M) (hiP : ZFSet.IsZFPartialFunc i)
    (G : Set ZFSet.{u}) :
    M.genericExtension {q : ZFSet.{u} | q ∈ qSet ∧ ZFSet.zfApp i q ∈ G} ⊆
      M.genericExtension G := by
  intro y hy
  have hHsub : ∀ q ∈ {q : ZFSet.{u} | q ∈ qSet ∧ ZFSet.zfApp i q ∈ G}, q ∈ qSet := fun _ h ↦ h.1
  rw [mem_genericExtension_iff_exists_isPName hM hqM hHsub] at hy
  obtain ⟨τ, hτM, hτP, rfl⟩ := hy
  exact mem_genericExtension_iff.mpr
    ⟨iPush i τ, (IsZFModel.iPush_mem_and_def hM hiM hiP).1 τ hτM, nameVal_iPush hτP⟩

/-- Bundled **Lemma `completemorphismextensions`** (`main.tex` L369–379): for any transitive `ZF`
model `M`, dense morphism `i ∈ M` from `Q` to `P`, and `M`-generic filter `G ⊆ P`, `H = i⁻¹(G)`
is `Q`-generic over `M`, `i_*(ẋ)_G = ẋ_H` for all `Q`-names `ẋ`, and `M[H] ⊆ M[G]`. -/
theorem completeMorphismExtensions {M : ZFClass.{u}} (hM : M.IsZFModel)
    {qSet leQ oneQ pSet leP oneP i : ZFSet.{u}}
    (hqM : qSet ∈ M) (hleQM : leQ ∈ M) (hpM : pSet ∈ M) (hlePM : leP ∈ M) (hiM : i ∈ M)
    (hQ : ZFSet.IsZFForcingPoset qSet leQ oneQ) (hP : ZFSet.IsZFForcingPoset pSet leP oneP)
    (hi : IsZFDenseMorphism qSet leQ oneQ pSet leP oneP i)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leP oneP G) :
    let H : Set ZFSet.{u} := {q : ZFSet.{u} | q ∈ qSet ∧ ZFSet.zfApp i q ∈ G}
    M.IsGenericFilter qSet leQ oneQ H ∧
    (∀ τ, IsPName qSet τ → ZFSet.nameVal G (iPush i τ) = ZFSet.nameVal H τ) ∧
    M.genericExtension H ⊆ M.genericExtension G :=
  ⟨isGenericFilter_preimage hM hqM hleQM hpM hlePM hiM hQ hP hi hG,
   fun _ hτ ↦ nameVal_iPush hτ,
   genericExtension_preimage_subset hM hqM hiM hi.1.isZFPartialFunc G⟩

/-- **Lemma (L381–388)** (`eq_of_isGenericFilter_subset`): if `G ⊆ H` are both `M`-generic filters
on `(pSet, leSet, one)` over a transitive `ZF` model `M`, then `G = H`. -/
theorem eq_of_isGenericFilter_subset {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hpM : pSet ∈ M) (hleM : leSet ∈ M)
    (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    {G H : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G)
    (hH : M.IsGenericFilter pSet leSet one H) (hsub : G ⊆ H) :
    G = H := by
  ext h
  refine ⟨fun hmem ↦ hsub hmem, fun hmem ↦ ?_⟩
  have hhP : h ∈ pSet := hH.1 h hmem
  have hhM : h ∈ M := hM.isTransitiveClass.mem_of_mem hpM hhP
  let D := pSet.sep fun p ↦ ZFSet.pair p h ∈ leSet ∨ ¬ IsZFCompat pSet leSet p h
  have hdD : IsDef M 1 fun xs ↦
      ZFSet.pair (xs 0).1 h ∈ leSet ∨ ¬ IsZFCompat pSet leSet (xs 0).1 h :=
    ((isDef_pairMem_fixedRight hM ⟨leSet, hleM⟩ ⟨h, hhM⟩).relabel ![0]).or
      ((IsDef.ex ((IsDef.of_mem_const 0 ⟨pSet, hpM⟩).and <|
        (isDef_pairMem_const hM ⟨leSet, hleM⟩ 0 1).and
          ((isDef_pairMem_fixedRight hM ⟨leSet, hleM⟩ ⟨h, hhM⟩).relabel ![0]))).not.congr
        fun _ ↦ not_congr
          ⟨fun ⟨r, hr, h1, h2⟩ ↦ ⟨⟨r, hM.isTransitiveClass.mem_of_mem hpM hr⟩, hr, h1, h2⟩,
           fun ⟨r, hr, h1, h2⟩ ↦ ⟨r.1, hr, h1, h2⟩⟩)
  have hDM : D ∈ M := hdD.sep_mem hM.isTransitiveClass hM.satisfiesComprehension hpM
  have hDdense : ∀ q ∈ pSet, ∃ d ∈ D, ZFSet.pair d q ∈ leSet := fun q hq ↦ by
    by_cases hcomp : IsZFCompat pSet leSet q h
    · obtain ⟨r, hr, hrq, hrh⟩ := hcomp
      exact ⟨r, ZFSet.mem_sep.mpr ⟨hr, .inl hrh⟩, hrq⟩
    · exact ⟨q, ZFSet.mem_sep.mpr ⟨hq, .inr hcomp⟩, hP.2.2.1 q hq⟩
  obtain ⟨s, hsG, hsD⟩ := hG.2.2.2.2 D hDM ZFSet.sep_subset hDdense
  obtain ⟨hsP, hcase⟩ := ZFSet.mem_sep.mp hsD
  rcases hcase with hsh | hno
  · exact hG.2.2.1 s hsG h hhP hsh
  · obtain ⟨r, hrG, hrs, hrh⟩ := hH.2.2.2.1 s (hsub hsG) h hmem
    exact (hno ⟨r, hH.1 r hrG, hrs, hrh⟩).elim

end DenseExtensions


/-! ### 3. `Theo forcinganddensemorphism`: Generic Extension and Syntactic Forcing Equivalence -/


/-- Along any dense morphism `i : Q → P`, evaluating `iPull qSet pSet leP i τ` under `H` matches
evaluating `τ` under the upward closure `G = {p ∈ pSet | ∃ q ∈ H, i(q) ≤ p}` whenever `τ` is a
`pSet`-name. -/
theorem nameVal_iPull {qSet pSet leP i : ZFSet.{u}}
    {H : Set ZFSet.{u}} (hHsub : ∀ q ∈ H, q ∈ qSet)
    {τ : ZFSet.{u}} (hτ : IsPName pSet τ) :
    nameVal H (iPull qSet pSet leP i τ) =
      nameVal {p : ZFSet.{u} | p ∈ pSet ∧ ∃ q ∈ H, pair (zfApp i q) p ∈ leP} τ := by
  induction τ using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
  | h τ ih =>
    rw [isPName_iff] at hτ
    ext y
    rw [mem_nameVal_iff, mem_nameVal_iff]
    constructor
    · rintro ⟨σ', q, hqH, hmem, rfl⟩
      obtain ⟨σ, p, q', hp, _, hσp, hle, heq⟩ := mem_iPull_iff.mp hmem
      obtain ⟨hσeq, hqeq⟩ := pair_injective heq
      subst hσeq hqeq
      obtain ⟨_, _, heq', _, hσ⟩ := hτ (pair σ p) hσp
      obtain ⟨rfl, rfl⟩ := pair_injective heq'
      exact ⟨σ, p, ⟨hp, q', hqH, hle⟩, hσp, (ih σ (rank_lt_of_pair_mem hσp) hσ).symm⟩
    · rintro ⟨σ, p, ⟨hp, q, hqH, hle⟩, hσp, rfl⟩
      obtain ⟨_, _, heq', _, hσ⟩ := hτ (pair σ p) hσp
      obtain ⟨rfl, rfl⟩ := pair_injective heq'
      exact ⟨iPull qSet pSet leP i σ, q, hqH,
        mem_iPull_iff.mpr ⟨σ, p, q, hp, hHsub q hqH, hσp, hle, rfl⟩,
        ih σ (rank_lt_of_pair_mem hσp) hσ⟩

private lemma forcesEqHalf_iPush_mp {qSet leQ oneQ pSet leP oneP i x y q : ZFSet.{u}}
    (hQ : IsZFForcingPoset qSet leQ oneQ) (hP : IsZFForcingPoset pSet leP oneP)
    (hi : IsZFDenseMorphism qSet leQ oneQ pSet leP oneP i)
    (hx : IsPName qSet x) (hy : IsPName qSet y) (hq : q ∈ qSet)
    (ih : ∀ σ π : ZFSet.{u}, IsPName qSet σ → IsPName qSet π →
      max σ.rank π.rank < max x.rank y.rank →
      ∀ r ∈ qSet, ForcesEq qSet leQ r σ π ↔ ForcesEq pSet leP (zfApp i r) (iPush i σ) (iPush i π))
    (hsub : ∀ σ s, pair σ s ∈ x → ∀ r ∈ qSet, pair r q ∈ leQ → pair r s ∈ leQ →
      ∃ r' ∈ qSet, pair r' r ∈ leQ ∧ ∃ π t, pair π t ∈ y ∧ pair r' t ∈ leQ ∧
        ForcesEq qSet leQ r' σ π) :
    ∀ σ' s', pair σ' s' ∈ iPush i x → ∀ p ∈ pSet, pair p (zfApp i q) ∈ leP → pair p s' ∈ leP →
      ∃ p' ∈ pSet, pair p' p ∈ leP ∧ ∃ π' t', pair π' t' ∈ iPush i y ∧ pair p' t' ∈ leP ∧
        ForcesEq pSet leP p' σ' π' := by
  have hx' := isPName_iff.mp hx
  have hy' := isPName_iff.mp hy
  have hiq : zfApp i q ∈ pSet := zfApp_mem_of_isFunc hi.1 hq
  intro σ' s' hσ' p hp hpq hps'
  obtain ⟨σ, s, hσs, heq⟩ := mem_iPush_iff.mp hσ'
  obtain ⟨rfl, rfl⟩ := pair_injective heq
  obtain ⟨_, _, heq', hsQ, hσQ⟩ := hx' (pair σ s) hσs
  obtain ⟨rfl, rfl⟩ := pair_injective heq'
  obtain ⟨a, ha, hap⟩ := hi.2.2.2.2 p hp
  have haq : IsZFCompat pSet leP (zfApp i a) (zfApp i q) :=
    ⟨zfApp i a, zfApp_mem_of_isFunc hi.1 ha,
      hP.2.2.1 _ (zfApp_mem_of_isFunc hi.1 ha),
      hP.2.2.2.1 _ (zfApp_mem_of_isFunc hi.1 ha) _ hp _ hiq hap hpq⟩
  obtain ⟨b, hb, hba, hbq⟩ := (hi.compat ha hq).mp haq
  have hbs : IsZFCompat pSet leP (zfApp i b) (zfApp i s) :=
    ⟨zfApp i b, zfApp_mem_of_isFunc hi.1 hb,
      hP.2.2.1 _ (zfApp_mem_of_isFunc hi.1 hb),
      hP.2.2.2.1 _ (zfApp_mem_of_isFunc hi.1 hb) _ hp _
        (zfApp_mem_of_isFunc hi.1 hsQ)
        (hP.2.2.2.1 _ (zfApp_mem_of_isFunc hi.1 hb) _ (zfApp_mem_of_isFunc hi.1 ha)
          _ hp (hi.2.2.1 a ha b hb hba) hap) hps'⟩
  obtain ⟨r, hr, hrb, hrs⟩ := (hi.compat hb hsQ).mp hbs
  have hrq : pair r q ∈ leQ := hQ.2.2.2.1 r hr b hb q hq hrb hbq
  obtain ⟨r', hr', hr'r, π, t, hπt, hr't, hEq⟩ := hsub σ s hσs r hr hrq hrs
  obtain ⟨_, _, heq'', htQ, hπQ⟩ := hy' (pair π t) hπt
  obtain ⟨rfl, rfl⟩ := pair_injective heq''
  have hlt : max σ.rank π.rank < max x.rank y.rank :=
    max_lt ((rank_lt_of_pair_mem hσs).trans_le (le_max_left _ _))
      ((rank_lt_of_pair_mem hπt).trans_le (le_max_right _ _))
  have hir'p : pair (zfApp i r') p ∈ leP :=
    hP.2.2.2.1 _ (zfApp_mem_of_isFunc hi.1 hr') _
      (zfApp_mem_of_isFunc hi.1 ha) _ hp
      (hP.2.2.2.1 _ (zfApp_mem_of_isFunc hi.1 hr') _
        (zfApp_mem_of_isFunc hi.1 hb) _ (zfApp_mem_of_isFunc hi.1 ha)
        (hi.2.2.1 b hb r' hr' (hQ.2.2.2.1 r' hr' r hr b hb hr'r hrb))
        (hi.2.2.1 a ha b hb hba)) hap
  exact ⟨zfApp i r', zfApp_mem_of_isFunc hi.1 hr', hir'p,
    iPush i π, zfApp i t, mem_iPush_iff.mpr ⟨π, t, hπt, rfl⟩,
    hi.2.2.1 t htQ r' hr' hr't, (ih σ π hσQ hπQ hlt r' hr').mp hEq⟩

private lemma forcesEqHalf_iPush_mpr {qSet leQ oneQ pSet leP oneP i x y q : ZFSet.{u}}
    (hQ : IsZFForcingPoset qSet leQ oneQ) (hP : IsZFForcingPoset pSet leP oneP)
    (hi : IsZFDenseMorphism qSet leQ oneQ pSet leP oneP i)
    (hx : IsPName qSet x) (hy : IsPName qSet y) (hq : q ∈ qSet)
    (ih : ∀ σ π : ZFSet.{u}, IsPName qSet σ → IsPName qSet π →
      max σ.rank π.rank < max x.rank y.rank →
      ∀ r ∈ qSet, ForcesEq qSet leQ r σ π ↔ ForcesEq pSet leP (zfApp i r) (iPush i σ) (iPush i π))
    (hsub : ∀ σ' s', pair σ' s' ∈ iPush i x → ∀ p ∈ pSet,
      pair p (zfApp i q) ∈ leP → pair p s' ∈ leP →
      ∃ p' ∈ pSet, pair p' p ∈ leP ∧ ∃ π' t', pair π' t' ∈ iPush i y ∧ pair p' t' ∈ leP ∧
        ForcesEq pSet leP p' σ' π') :
    ∀ σ s, pair σ s ∈ x → ∀ r ∈ qSet, pair r q ∈ leQ → pair r s ∈ leQ →
      ∃ r' ∈ qSet, pair r' r ∈ leQ ∧ ∃ π t, pair π t ∈ y ∧ pair r' t ∈ leQ ∧
        ForcesEq qSet leQ r' σ π := by
  have hx' := isPName_iff.mp hx
  have hy' := isPName_iff.mp hy
  intro σ s hσs r hr hrq hrs
  obtain ⟨_, _, heq', hsQ, hσQ⟩ := hx' (pair σ s) hσs
  obtain ⟨rfl, rfl⟩ := pair_injective heq'
  have hir : zfApp i r ∈ pSet := zfApp_mem_of_isFunc hi.1 hr
  obtain ⟨p', hp', hp'r, π', t', hπ', hp't', hEq⟩ :=
    hsub (iPush i σ) (zfApp i s) (mem_iPush_iff.mpr ⟨σ, s, hσs, rfl⟩)
      (zfApp i r) hir (hi.2.2.1 q hq r hr hrq) (hi.2.2.1 s hsQ r hr hrs)
  obtain ⟨π, t, hπt, heq⟩ := mem_iPush_iff.mp hπ'
  obtain ⟨rfl, rfl⟩ := pair_injective heq
  obtain ⟨_, _, heq'', htQ, hπQ⟩ := hy' (pair π t) hπt
  obtain ⟨rfl, rfl⟩ := pair_injective heq''
  obtain ⟨a, ha, hap'⟩ := hi.2.2.2.2 p' hp'
  have har : IsZFCompat pSet leP (zfApp i a) (zfApp i r) :=
    ⟨zfApp i a, zfApp_mem_of_isFunc hi.1 ha,
      hP.2.2.1 _ (zfApp_mem_of_isFunc hi.1 ha),
      hP.2.2.2.1 _ (zfApp_mem_of_isFunc hi.1 ha) _ hp' _ hir hap' hp'r⟩
  obtain ⟨b, hb, hba, hbr⟩ := (hi.compat ha hr).mp har
  have hbt : IsZFCompat pSet leP (zfApp i b) (zfApp i t) :=
    ⟨zfApp i b, zfApp_mem_of_isFunc hi.1 hb,
      hP.2.2.1 _ (zfApp_mem_of_isFunc hi.1 hb),
      hP.2.2.2.1 _ (zfApp_mem_of_isFunc hi.1 hb) _ hp' _
        (zfApp_mem_of_isFunc hi.1 htQ)
        (hP.2.2.2.1 _ (zfApp_mem_of_isFunc hi.1 hb) _
          (zfApp_mem_of_isFunc hi.1 ha) _ hp' (hi.2.2.1 a ha b hb hba) hap') hp't'⟩
  obtain ⟨r', hr', hr'b, hr't⟩ := (hi.compat hb htQ).mp hbt
  have hir'p' : pair (zfApp i r') p' ∈ leP :=
    hP.2.2.2.1 _ (zfApp_mem_of_isFunc hi.1 hr') _
      (zfApp_mem_of_isFunc hi.1 ha) _ hp'
      (hP.2.2.2.1 _ (zfApp_mem_of_isFunc hi.1 hr') _
        (zfApp_mem_of_isFunc hi.1 hb) _ (zfApp_mem_of_isFunc hi.1 ha)
        (hi.2.2.1 b hb r' hr' hr'b) (hi.2.2.1 a ha b hb hba)) hap'
  have hlt : max σ.rank π.rank < max x.rank y.rank :=
    max_lt ((rank_lt_of_pair_mem hσs).trans_le (le_max_left _ _))
      ((rank_lt_of_pair_mem hπt).trans_le (le_max_right _ _))
  exact ⟨r', hr', hQ.2.2.2.1 r' hr' b hb r hr hr'b hbr, π, t, hπt, hr't,
    (ih σ π hσQ hπQ hlt r' hr').mpr (hEq.mono hP (zfApp_mem_of_isFunc hi.1 hr') hir'p')⟩

/-- `i_*` preserves and reflects atomic equality forcing `ForcesEq` on `qSet`-names. -/
theorem forcesEq_iPush_iff {qSet leQ oneQ pSet leP oneP i x y q : ZFSet.{u}}
    (hQ : IsZFForcingPoset qSet leQ oneQ) (hP : IsZFForcingPoset pSet leP oneP)
    (hi : IsZFDenseMorphism qSet leQ oneQ pSet leP oneP i)
    (hx : IsPName qSet x) (hy : IsPName qSet y) (hq : q ∈ qSet) :
    ForcesEq qSet leQ q x y ↔
      ForcesEq pSet leP (zfApp i q) (iPush i x) (iPush i y) := by
  let rel : (ZFSet.{u} × ZFSet.{u}) → (ZFSet.{u} × ZFSet.{u}) → Prop :=
    InvImage (· < ·) fun xy ↦ max xy.1.rank xy.2.rank
  have wfRel : WellFounded rel := InvImage.wf _ wellFounded_lt
  suffices hmain : ∀ xy : ZFSet.{u} × ZFSet.{u},
      IsPName qSet xy.1 → IsPName qSet xy.2 → ∀ r ∈ qSet,
        ForcesEq qSet leQ r xy.1 xy.2 ↔
          ForcesEq pSet leP (zfApp i r) (iPush i xy.1) (iPush i xy.2) from
    hmain (x, y) hx hy q hq
  intro xy
  induction xy using wfRel.induction with
  | h xy ih =>
    rcases xy with ⟨x, y⟩
    intro hx hy r hr
    have ih1 : ∀ σ π, IsPName qSet σ → IsPName qSet π → max σ.rank π.rank < max x.rank y.rank →
        ∀ u ∈ qSet,
          ForcesEq qSet leQ u σ π ↔ ForcesEq pSet leP (zfApp i u) (iPush i σ) (iPush i π) :=
      fun σ π hσ hπ hlt u hu ↦ ih (σ, π) hlt hσ hπ u hu
    have ih2 : ∀ π σ, IsPName qSet π → IsPName qSet σ → max π.rank σ.rank < max y.rank x.rank →
        ∀ u ∈ qSet,
          ForcesEq qSet leQ u π σ ↔ ForcesEq pSet leP (zfApp i u) (iPush i π) (iPush i σ) :=
      fun π σ hπ hσ hlt u hu ↦
        ih (π, σ) (by change max π.rank σ.rank < max x.rank y.rank; rwa [max_comm x.rank y.rank])
          hπ hσ u hu
    rw [forcesEq_iff, forcesEq_iff]
    constructor
    · rintro ⟨_, h1, h2⟩
      refine ⟨zfApp_mem_of_isFunc hi.1 hr,
        forcesEqHalf_iPush_mp hQ hP hi hx hy hr ih1 h1, fun π' t' hπ' p hp hpr hpt' ↦ ?_⟩
      have h2' : ∀ π t, pair π t ∈ y → ∀ u ∈ qSet, pair u r ∈ leQ → pair u t ∈ leQ →
          ∃ r' ∈ qSet, pair r' u ∈ leQ ∧ ∃ σ s, pair σ s ∈ x ∧ pair r' s ∈ leQ ∧
            ForcesEq qSet leQ r' π σ := fun π t hπ u hu hur hut ↦
        let ⟨r', hr', hr'u, σ, s, hσ, hr's, hEq⟩ := h2 π t hπ u hu hur hut
        ⟨r', hr', hr'u, σ, s, hσ, hr's, forcesEq_symm hEq⟩
      obtain ⟨p', hp', hp'p, σ', s', hσ', hp's', hEq⟩ :=
        forcesEqHalf_iPush_mp hQ hP hi hy hx hr ih2 h2' π' t' hπ' p hp hpr hpt'
      exact ⟨p', hp', hp'p, σ', s', hσ', hp's', forcesEq_symm hEq⟩
    · rintro ⟨_, h1, h2⟩
      refine ⟨hr, forcesEqHalf_iPush_mpr hQ hP hi hx hy hr ih1 h1,
        fun π t hπ u hu hur hut ↦ ?_⟩
      have h2' : ∀ π' t', pair π' t' ∈ iPush i y → ∀ p ∈ pSet,
          pair p (zfApp i r) ∈ leP → pair p t' ∈ leP →
          ∃ p' ∈ pSet, pair p' p ∈ leP ∧ ∃ σ' s', pair σ' s' ∈ iPush i x ∧ pair p' s' ∈ leP ∧
            ForcesEq pSet leP p' π' σ' := fun π' t' hπ' p hp hpr hpt' ↦
        let ⟨p', hp', hp'p, σ', s', hσ', hp's', hEq⟩ := h2 π' t' hπ' p hp hpr hpt'
        ⟨p', hp', hp'p, σ', s', hσ', hp's', forcesEq_symm hEq⟩
      obtain ⟨r', hr', hr'u, σ, s, hσ, hr's, hEq⟩ :=
        forcesEqHalf_iPush_mpr hQ hP hi hy hx hr ih2 h2' π t hπ u hu hur hut
      exact ⟨r', hr', hr'u, σ, s, hσ, hr's, forcesEq_symm hEq⟩

/-- `i_*` preserves and reflects atomic membership forcing `ForcesMem` on `qSet`-names. -/
theorem forcesMem_iPush_iff {qSet leQ oneQ pSet leP oneP i x y q : ZFSet.{u}}
    (hQ : IsZFForcingPoset qSet leQ oneQ) (hP : IsZFForcingPoset pSet leP oneP)
    (hi : IsZFDenseMorphism qSet leQ oneQ pSet leP oneP i)
    (hx : IsPName qSet x) (hy : IsPName qSet y) (hq : q ∈ qSet) :
    ForcesMem qSet leQ q x y ↔
      ForcesMem pSet leP (zfApp i q) (iPush i x) (iPush i y) := by
  have hy' := isPName_iff.mp hy
  have hiq : zfApp i q ∈ pSet := zfApp_mem_of_isFunc hi.1 hq
  rw [forcesMem_iff, forcesMem_iff]
  constructor
  · rintro ⟨_, hmem⟩
    refine ⟨hiq, fun p hp hpq ↦ ?_⟩
    obtain ⟨a, ha, hap⟩ := hi.2.2.2.2 p hp
    have haq : IsZFCompat pSet leP (zfApp i a) (zfApp i q) :=
      ⟨zfApp i a, zfApp_mem_of_isFunc hi.1 ha,
        hP.2.2.1 _ (zfApp_mem_of_isFunc hi.1 ha),
        hP.2.2.2.1 _ (zfApp_mem_of_isFunc hi.1 ha) _ hp _ hiq hap hpq⟩
    obtain ⟨r, hr, hra, hrq⟩ := (hi.compat ha hq).mp haq
    obtain ⟨r', hr', hr'r, π, t, hπt, hr't, hEq⟩ := hmem r hr hrq
    obtain ⟨_, _, heq', htQ, hπQ⟩ := hy' (pair π t) hπt
    obtain ⟨rfl, rfl⟩ := pair_injective heq'
    have hir'p : pair (zfApp i r') p ∈ leP :=
      hP.2.2.2.1 _ (zfApp_mem_of_isFunc hi.1 hr') _
        (zfApp_mem_of_isFunc hi.1 ha) _ hp
        (hP.2.2.2.1 _ (zfApp_mem_of_isFunc hi.1 hr') _
          (zfApp_mem_of_isFunc hi.1 hr) _ (zfApp_mem_of_isFunc hi.1 ha)
          (hi.2.2.1 r hr r' hr' hr'r) (hi.2.2.1 a ha r hr hra)) hap
    exact ⟨zfApp i r', zfApp_mem_of_isFunc hi.1 hr', hir'p,
      iPush i π, zfApp i t, mem_iPush_iff.mpr ⟨π, t, hπt, rfl⟩,
      hi.2.2.1 t htQ r' hr' hr't, (forcesEq_iPush_iff hQ hP hi hx hπQ hr').mp hEq⟩
  · rintro ⟨_, hmem⟩
    refine ⟨hq, fun r hr hrq ↦ ?_⟩
    have hir : zfApp i r ∈ pSet := zfApp_mem_of_isFunc hi.1 hr
    obtain ⟨p', hp', hp'r, π', t', hπ', hp't', hEq⟩ :=
      hmem (zfApp i r) hir (hi.2.2.1 q hq r hr hrq)
    obtain ⟨π, t, hπt, heq⟩ := mem_iPush_iff.mp hπ'
    obtain ⟨rfl, rfl⟩ := pair_injective heq
    obtain ⟨_, _, heq', htQ, hπQ⟩ := hy' (pair π t) hπt
    obtain ⟨rfl, rfl⟩ := pair_injective heq'
    obtain ⟨a, ha, hap'⟩ := hi.2.2.2.2 p' hp'
    have har : IsZFCompat pSet leP (zfApp i a) (zfApp i r) :=
      ⟨zfApp i a, zfApp_mem_of_isFunc hi.1 ha,
        hP.2.2.1 _ (zfApp_mem_of_isFunc hi.1 ha),
        hP.2.2.2.1 _ (zfApp_mem_of_isFunc hi.1 ha) _ hp' _ hir hap' hp'r⟩
    obtain ⟨b, hb, hba, hbr⟩ := (hi.compat ha hr).mp har
    have hbt : IsZFCompat pSet leP (zfApp i b) (zfApp i t) :=
      ⟨zfApp i b, zfApp_mem_of_isFunc hi.1 hb,
        hP.2.2.1 _ (zfApp_mem_of_isFunc hi.1 hb),
        hP.2.2.2.1 _ (zfApp_mem_of_isFunc hi.1 hb) _ hp' _
          (zfApp_mem_of_isFunc hi.1 htQ)
          (hP.2.2.2.1 _ (zfApp_mem_of_isFunc hi.1 hb) _
            (zfApp_mem_of_isFunc hi.1 ha) _ hp' (hi.2.2.1 a ha b hb hba) hap') hp't'⟩
    obtain ⟨r', hr', hr'b, hr't⟩ := (hi.compat hb htQ).mp hbt
    have hir'p' : pair (zfApp i r') p' ∈ leP :=
      hP.2.2.2.1 _ (zfApp_mem_of_isFunc hi.1 hr') _
        (zfApp_mem_of_isFunc hi.1 ha) _ hp'
        (hP.2.2.2.1 _ (zfApp_mem_of_isFunc hi.1 hr') _
          (zfApp_mem_of_isFunc hi.1 hb) _ (zfApp_mem_of_isFunc hi.1 ha)
          (hi.2.2.1 b hb r' hr' hr'b) (hi.2.2.1 a ha b hb hba)) hap'
    exact ⟨r', hr', hQ.2.2.2.1 r' hr' b hb r hr hr'b hbr, π, t, hπt, hr't,
      (forcesEq_iPush_iff hQ hP hi hx hπQ hr').mpr
        (hEq.mono hP (zfApp_mem_of_isFunc hi.1 hr') hir'p')⟩

/-- Every `pSet`-name `τ` is forced equal by `oneP` to `i_*(i^*(τ))` along any dense morphism
`i : Q → P`. -/
theorem forcesEq_one_iPush_iPull {qSet leQ oneQ pSet leP oneP i : ZFSet.{u}}
    (hP : IsZFForcingPoset pSet leP oneP)
    (hi : IsZFDenseMorphism qSet leQ oneQ pSet leP oneP i) :
    ∀ τ : ZFSet.{u}, IsPName pSet τ →
      ForcesEq pSet leP oneP (iPush i (iPull qSet pSet leP i τ)) τ := by
  intro τ
  induction τ using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
  | h τ ih =>
    intro hτ
    have hτ' := isPName_iff.mp hτ
    refine forcesEq_iff.mpr ⟨hP.1, fun σ' s' hσ' r hr _ hrs' ↦ ?_, fun σ s hσ r hr _ hrs ↦ ?_⟩
    · obtain ⟨π', q, hπ', heq⟩ := mem_iPush_iff.mp hσ'
      obtain ⟨rfl, rfl⟩ := pair_injective heq
      obtain ⟨σ, p, q', hp, hq', hσp, hqp, heq'⟩ := mem_iPull_iff.mp hπ'
      obtain ⟨rfl, rfl⟩ := pair_injective heq'
      obtain ⟨_, _, heq'', _, hσP⟩ := hτ' (pair σ p) hσp
      obtain ⟨rfl, rfl⟩ := pair_injective heq''
      have hrp : pair r p ∈ leP :=
        hP.2.2.2.1 r hr (zfApp i q') (zfApp_mem_of_isFunc hi.1 hq') p hp hrs' hqp
      have hEq := ih σ (rank_lt_of_pair_mem hσp) hσP
      exact ⟨r, hr, hP.2.2.1 r hr, σ, p, hσp, hrp, hEq.mono hP hr (hP.2.2.2.2 r hr)⟩
    · obtain ⟨_, _, heq', hsP, hσP⟩ := hτ' (pair σ s) hσ
      obtain ⟨rfl, rfl⟩ := pair_injective heq'
      obtain ⟨q, hq, hqr⟩ := hi.2.2.2.2 r hr
      have hqs : pair (zfApp i q) s ∈ leP :=
        hP.2.2.2.1 (zfApp i q) (zfApp_mem_of_isFunc hi.1 hq) r hr s hsP hqr hrs
      have hmem : pair (iPush i (iPull qSet pSet leP i σ)) (zfApp i q) ∈
          iPush i (iPull qSet pSet leP i τ) :=
        mem_iPush_iff.mpr ⟨iPull qSet pSet leP i σ, q,
          mem_iPull_iff.mpr ⟨σ, s, q, hsP, hq, hσ, hqs, rfl⟩, rfl⟩
      have hEq := ih σ (rank_lt_of_pair_mem hσ) hσP
      exact ⟨zfApp i q, zfApp_mem_of_isFunc hi.1 hq, hqr,
        iPush i (iPull qSet pSet leP i σ), zfApp i q, hmem,
        hP.2.2.1 _ (zfApp_mem_of_isFunc hi.1 hq),
        hEq.mono hP (zfApp_mem_of_isFunc hi.1 hq)
          (hP.2.2.2.2 _ (zfApp_mem_of_isFunc hi.1 hq))⟩



section DenseTheorem

/-- **Theorem `forcinganddensemorphism` (1)** (`L393`): pushing forward a `Q`-generic filter `H`
along `i` generates a `P`-generic filter `G = {p ∈ P | ∃ q ∈ H, i(q) ≤ p}` with `i⁻¹(G) = H`.
-/
theorem isGenericFilter_image_up {M : ZFClass.{u}} (hM : M.IsZFModel)
    {qSet leQ oneQ pSet leP oneP i : ZFSet.{u}}
    (hqM : qSet ∈ M) (hleQM : leQ ∈ M) (hpM : pSet ∈ M) (hlePM : leP ∈ M) (hiM : i ∈ M)
    (hQ : ZFSet.IsZFForcingPoset qSet leQ oneQ) (hP : ZFSet.IsZFForcingPoset pSet leP oneP)
    (hi : IsZFDenseMorphism qSet leQ oneQ pSet leP oneP i)
    {H : Set ZFSet.{u}} (hH : M.IsGenericFilter qSet leQ oneQ H) :
    let G : Set ZFSet.{u} :=
      {p : ZFSet.{u} | p ∈ pSet ∧ ∃ q ∈ H, ZFSet.pair (ZFSet.zfApp i q) p ∈ leP}
    M.IsGenericFilter pSet leP oneP G ∧
    {q : ZFSet.{u} | q ∈ qSet ∧ ZFSet.zfApp i q ∈ G} = H := by
  let G : Set ZFSet.{u} :=
    {p : ZFSet.{u} | p ∈ pSet ∧ ∃ q ∈ H, ZFSet.pair (ZFSet.zfApp i q) p ∈ leP}
  have hG : M.IsGenericFilter pSet leP oneP G := by
    refine ⟨fun _ hp ↦ hp.1, ⟨hP.1, oneQ, hH.2.1, hi.2.1 ▸ hP.2.2.1 oneP hP.1⟩,
      fun p hp p' hp' hpp' ↦ ?_, fun p₁ hp₁ p₂ hp₂ ↦ ?_, fun D hDM hDsub hDdense ↦ ?_⟩
    · obtain ⟨hpP, q, hqH, hqp⟩ := hp
      exact ⟨hp', q, hqH,
        hP.2.2.2.1 (ZFSet.zfApp i q) (zfApp_mem_of_isFunc hi.1 (hH.1 q hqH)) p hpP p' hp' hqp
          hpp'⟩
    · obtain ⟨hp₁P, q₁, hq₁H, hq₁p₁⟩ := hp₁
      obtain ⟨hp₂P, q₂, hq₂H, hq₂p₂⟩ := hp₂
      obtain ⟨r, hrH, hrq₁, hrq₂⟩ := hH.2.2.2.1 q₁ hq₁H q₂ hq₂H
      have hir : ZFSet.zfApp i r ∈ pSet := zfApp_mem_of_isFunc hi.1 (hH.1 r hrH)
      exact ⟨ZFSet.zfApp i r, ⟨hir, r, hrH, hP.2.2.1 _ hir⟩,
        hP.2.2.2.1 _ hir _ (zfApp_mem_of_isFunc hi.1 (hH.1 q₁ hq₁H)) _ hp₁P
          (hi.2.2.1 q₁ (hH.1 q₁ hq₁H) r (hH.1 r hrH) hrq₁) hq₁p₁,
        hP.2.2.2.1 _ hir _ (zfApp_mem_of_isFunc hi.1 (hH.1 q₂ hq₂H)) _ hp₂P
          (hi.2.2.1 q₂ (hH.1 q₂ hq₂H) r (hH.1 r hrH) hrq₂) hq₂p₂⟩
    · have hdPre : IsDef M 1 fun xs ↦
          (xs 0).1 ∈ qSet ∧ ∃ d ∈ D, ZFSet.pair (ZFSet.zfApp i (xs 0).1) d ∈ leP :=
        ((IsDef.of_mem_const 0 ⟨qSet, hqM⟩).and <|
          IsDef.ex ((IsDef.of_mem_const 0 ⟨D, hDM⟩).and <|
            IsDef.ex ((IsDef.of_mem_const 0 ⟨pSet, hpM⟩).and <|
              (isDef_pairMem_const hM ⟨i, hiM⟩ 2 0).and
              (isDef_pairMem_const hM ⟨leP, hlePM⟩ 0 1)))).congr fun xs ↦ by
          constructor
          · rintro ⟨hq, d, hd, hle⟩
            have hidP := zfApp_mem_of_isFunc hi.1 hq
            exact ⟨hq, ⟨d, hM.isTransitiveClass.mem_of_mem hDM hd⟩, hd,
              ⟨ZFSet.zfApp i (xs 0).1, hM.isTransitiveClass.mem_of_mem hpM hidP⟩, hidP,
              ZFSet.pair_zfApp_mem ((ZFSet.isFunc_iff_partialFunc.mp hi.1).2.1.symm ▸ hq), hle⟩
          · rintro ⟨hq, d, hd, r, _, hqr, hle⟩
            have hr_eq : r.1 = ZFSet.zfApp i (xs 0).1 :=
              (ZFSet.zfApp_eq_of_pair_mem hi.1.isZFPartialFunc hqr).symm
            exact ⟨hq, d.1, hd, hr_eq ▸ hle⟩
      let E := qSet.sep fun q ↦ q ∈ qSet ∧ ∃ d ∈ D, ZFSet.pair (ZFSet.zfApp i q) d ∈ leP
      have hEM : E ∈ M := hdPre.sep_mem hM.isTransitiveClass hM.satisfiesComprehension hqM
      have hEdense : ∀ q ∈ qSet, ∃ e ∈ E, ZFSet.pair e q ∈ leQ := fun q hq ↦ by
        obtain ⟨d, hdD, hdq⟩ := hDdense (ZFSet.zfApp i q) (zfApp_mem_of_isFunc hi.1 hq)
        obtain ⟨a, ha, had⟩ := hi.2.2.2.2 d (hDsub hdD)
        have haq : IsZFCompat pSet leP (ZFSet.zfApp i a) (ZFSet.zfApp i q) :=
          ⟨ZFSet.zfApp i a, zfApp_mem_of_isFunc hi.1 ha,
            hP.2.2.1 _ (zfApp_mem_of_isFunc hi.1 ha),
            hP.2.2.2.1 _ (zfApp_mem_of_isFunc hi.1 ha) _ (hDsub hdD) _
              (zfApp_mem_of_isFunc hi.1 hq) had hdq⟩
        obtain ⟨r, hr, hra, hrq⟩ := (hi.compat ha hq).mp haq
        have hrd : ZFSet.pair (ZFSet.zfApp i r) d ∈ leP :=
          hP.2.2.2.1 _ (zfApp_mem_of_isFunc hi.1 hr) _ (zfApp_mem_of_isFunc hi.1 ha) _
            (hDsub hdD) (hi.2.2.1 a ha r hr hra) had
        exact ⟨r, ZFSet.mem_sep.mpr ⟨hr, hr, d, hdD, hrd⟩, hrq⟩
      obtain ⟨q, hqH, hqE⟩ := hH.2.2.2.2 E hEM ZFSet.sep_subset hEdense
      obtain ⟨_, _, d, hdD, hqd⟩ := ZFSet.mem_sep.mp hqE
      exact ⟨d, ⟨hDsub hdD, q, hqH, hqd⟩, hdD⟩
  have hsub : H ⊆ {q : ZFSet.{u} | q ∈ qSet ∧ ZFSet.zfApp i q ∈ G} := fun q hqH ↦
    ⟨hH.1 q hqH, zfApp_mem_of_isFunc hi.1 (hH.1 q hqH), q, hqH,
      hP.2.2.1 _ (zfApp_mem_of_isFunc hi.1 (hH.1 q hqH))⟩
  exact ⟨hG, (eq_of_isGenericFilter_subset hM hqM hleQM hQ hH
    (isGenericFilter_preimage hM hqM hleQM hpM hlePM hiM hQ hP hi hG) hsub).symm⟩

/-- **Theorem `forcinganddensemorphism` (2)** (`L394`): pulling back a `P`-generic filter `G`
along `i` gives a `Q`-generic filter `H = i⁻¹(G)` whose upward closure in `P` equals `G`. -/
theorem eq_image_up_of_isGenericFilter {M : ZFClass.{u}} (hM : M.IsZFModel)
    {qSet leQ oneQ pSet leP oneP i : ZFSet.{u}}
    (hqM : qSet ∈ M) (hleQM : leQ ∈ M) (hpM : pSet ∈ M) (hlePM : leP ∈ M) (hiM : i ∈ M)
    (hQ : ZFSet.IsZFForcingPoset qSet leQ oneQ) (hP : ZFSet.IsZFForcingPoset pSet leP oneP)
    (hi : IsZFDenseMorphism qSet leQ oneQ pSet leP oneP i)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leP oneP G) :
    let H : Set ZFSet.{u} := {q : ZFSet.{u} | q ∈ qSet ∧ ZFSet.zfApp i q ∈ G}
    M.IsGenericFilter qSet leQ oneQ H ∧
    G = {p : ZFSet.{u} | p ∈ pSet ∧ ∃ q ∈ H, ZFSet.pair (ZFSet.zfApp i q) p ∈ leP} := by
  let H : Set ZFSet.{u} := {q : ZFSet.{u} | q ∈ qSet ∧ ZFSet.zfApp i q ∈ G}
  have hH : M.IsGenericFilter qSet leQ oneQ H :=
    isGenericFilter_preimage hM hqM hleQM hpM hlePM hiM hQ hP hi hG
  have hG' := (isGenericFilter_image_up hM hqM hleQM hpM hlePM hiM hQ hP hi hH).1
  have hsub : G ⊆ {p : ZFSet.{u} | p ∈ pSet ∧ ∃ q ∈ H, ZFSet.pair (ZFSet.zfApp i q) p ∈ leP} := by
    intro p hpG
    have hpP : p ∈ pSet := hG.1 p hpG
    have hpM' : p ∈ M := hM.isTransitiveClass.mem_of_mem hpM hpP
    refine ⟨hpP, ?_⟩
    let D := pSet.sep fun r ↦
      (∃ q ∈ qSet, r = ZFSet.zfApp i q ∧ ZFSet.pair r p ∈ leP) ∨ ¬ IsZFCompat pSet leP r p
    have hdD : IsDef M 1 fun xs ↦
        (∃ q ∈ qSet, (xs 0).1 = ZFSet.zfApp i q ∧ ZFSet.pair (xs 0).1 p ∈ leP) ∨
          ¬ IsZFCompat pSet leP (xs 0).1 p :=
      ((IsDef.ex ((IsDef.of_mem_const 0 ⟨qSet, hqM⟩).and <|
        (isDef_pairMem_const hM ⟨i, hiM⟩ 0 1).and
          ((isDef_pairMem_fixedRight hM ⟨leP, hlePM⟩ ⟨p, hpM'⟩).relabel ![1]))).congr
        fun xs ↦ by
        constructor
        · rintro ⟨q, hq, heq, hle⟩
          refine ⟨⟨q, hM.isTransitiveClass.mem_of_mem hqM hq⟩, hq, ?_, heq ▸ hle⟩
          exact heq ▸ ZFSet.pair_zfApp_mem
            ((ZFSet.isFunc_iff_partialFunc.mp hi.1).2.1.symm ▸ hq)
        · rintro ⟨q, hq, hqr, hle⟩
          have heq := (ZFSet.zfApp_eq_of_pair_mem hi.1.isZFPartialFunc hqr).symm
          exact ⟨q.1, hq, heq, heq ▸ hle⟩).or
        ((IsDef.ex ((IsDef.of_mem_const 0 ⟨pSet, hpM⟩).and <|
          (isDef_pairMem_const hM ⟨leP, hlePM⟩ 0 1).and
            ((isDef_pairMem_fixedRight hM ⟨leP, hlePM⟩ ⟨p, hpM'⟩).relabel ![0]))).not.congr
          fun _ ↦ not_congr
            ⟨fun ⟨t, ht, h1, h2⟩ ↦ ⟨⟨t, hM.isTransitiveClass.mem_of_mem hpM ht⟩, ht, h1, h2⟩,
             fun ⟨t, ht, h1, h2⟩ ↦ ⟨t.1, ht, h1, h2⟩⟩)
    have hDM : D ∈ M := hdD.sep_mem hM.isTransitiveClass hM.satisfiesComprehension hpM
    have hDdense : ∀ s ∈ pSet, ∃ d ∈ D, ZFSet.pair d s ∈ leP := fun s hs ↦ by
      by_cases hc : IsZFCompat pSet leP s p
      · obtain ⟨t, ht, hts, htp⟩ := hc
        obtain ⟨q, hq, hqt⟩ := hi.2.2.2.2 t ht
        have hiq : ZFSet.zfApp i q ∈ pSet := zfApp_mem_of_isFunc hi.1 hq
        exact ⟨ZFSet.zfApp i q,
          ZFSet.mem_sep.mpr ⟨hiq, .inl ⟨q, hq, rfl, hP.2.2.2.1 _ hiq _ ht _ hpP hqt htp⟩⟩,
          hP.2.2.2.1 _ hiq _ ht _ hs hqt hts⟩
      · exact ⟨s, ZFSet.mem_sep.mpr ⟨hs, .inr hc⟩, hP.2.2.1 s hs⟩
    obtain ⟨r, hrG, hrD⟩ := hG.2.2.2.2 D hDM ZFSet.sep_subset hDdense
    obtain ⟨_, hcase⟩ := ZFSet.mem_sep.mp hrD
    rcases hcase with ⟨q, hqQ, rfl, hle⟩ | hno
    · exact ⟨q, ⟨hqQ, hrG⟩, hle⟩
    · obtain ⟨t, htG, htr, htp⟩ := hG.2.2.2.1 r hrG p hpG
      exact (hno ⟨t, hG.1 t htG, htr, htp⟩).elim
  exact ⟨hH, eq_of_isGenericFilter_subset hM hpM hlePM hP hG hG' hsub⟩

/-- **Theorem `forcinganddensemorphism` (3)** (`L396`): whenever `H = i⁻¹(G)` and
`G = {p ∈ P | ∃ q ∈ H, i(q) ≤ p}`, the generic extensions coincide: `M[G] = M[H]`. -/
theorem genericExtension_eq_of_denseMorphism {M : ZFClass.{u}} (hM : M.IsZFModel)
    {qSet leQ oneQ pSet leP oneP i : ZFSet.{u}}
    (hqM : qSet ∈ M) (hpM : pSet ∈ M) (hlePM : leP ∈ M) (hiM : i ∈ M)
    (hi : IsZFDenseMorphism qSet leQ oneQ pSet leP oneP i)
    {G H : Set ZFSet.{u}}
    (hHsub : ∀ q ∈ H, q ∈ qSet)
    (hGsub : ∀ p ∈ G, p ∈ pSet)
    (hH_eq : H = {q : ZFSet.{u} | q ∈ qSet ∧ ZFSet.zfApp i q ∈ G})
    (hG_eq : G = {p : ZFSet.{u} | p ∈ pSet ∧ ∃ q ∈ H, ZFSet.pair (ZFSet.zfApp i q) p ∈ leP}) :
    M.genericExtension G = M.genericExtension H := by
  refine subset_antisymm ?_
    (hH_eq ▸ genericExtension_preimage_subset hM hqM hiM hi.1.isZFPartialFunc G)
  intro y hy
  rw [mem_genericExtension_iff_exists_isPName hM hpM hGsub] at hy
  obtain ⟨τ, hτM, hτP, rfl⟩ := hy
  refine mem_genericExtension_iff.mpr
    ⟨iPull qSet pSet leP i τ,
      (IsZFModel.iPull_mem_and_def hM hqM hpM hlePM hiM hi.1).1 τ hτM, ?_⟩
  rw [nameVal_iPull hHsub hτP, ← hG_eq]

/-- Syntactic forcing equivalence along a dense morphism `i : Q → P` (`Theo forcinganddensemorphism`
item 4, `BoundedFormula` form) for arbitrary transitive `ZF` models `M`. -/
theorem forces_iPush_iff {M : ZFClass.{u}} (hM : M.IsZFModel)
    {qSet leQ oneQ pSet leP oneP i : ZFSet.{u}}
    (hqM : qSet ∈ M) (hpM : pSet ∈ M) (hlePM : leP ∈ M) (hiM : i ∈ M)
    (hQ : ZFSet.IsZFForcingPoset qSet leQ oneQ) (hP : ZFSet.IsZFForcingPoset pSet leP oneP)
    (hi : IsZFDenseMorphism qSet leQ oneQ pSet leP oneP i) :
    ∀ {n : ℕ} (φ : Language.set.BoundedFormula Empty n) (τ : Fin n → M),
      (∀ k : Fin n, IsPName qSet (τ k).1) →
      ∀ q ∈ qSet,
        Forces M qSet leQ oneQ q φ τ ↔
          Forces M pSet leP oneP (ZFSet.zfApp i q) φ
            (fun k ↦ ⟨iPush i (τ k).1,
              (IsZFModel.iPush_mem_and_def hM hiM hi.1.isZFPartialFunc).1 _ (τ k).2⟩) := by
  intro n φ
  induction φ with
  | falsum => intro _ _ _ _; rfl
  | equal t₁ t₂ =>
    intro τ hτ q hq
    exact forcesEq_iPush_iff hQ hP hi (hτ _) (hτ _) hq
  | rel R ts =>
    cases R
    intro τ hτ q hq
    exact forcesMem_iPush_iff hQ hP hi (hτ _) (hτ _) hq
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro τ hτ q hq
    have hiq : ZFSet.zfApp i q ∈ pSet := zfApp_mem_of_isFunc hi.1 hq
    rw [forces_imp, forces_imp]
    constructor
    · rintro ⟨_, himp⟩
      refine ⟨hiq, fun p hp hpq hφ₁ ↦ Forces.of_dense hP hp fun p' hp' hp'p ↦ ?_⟩
      obtain ⟨a, ha, hap'⟩ := hi.2.2.2.2 p' hp'
      have haq : IsZFCompat pSet leP (ZFSet.zfApp i a) (ZFSet.zfApp i q) :=
        ⟨ZFSet.zfApp i a, zfApp_mem_of_isFunc hi.1 ha,
          hP.2.2.1 _ (zfApp_mem_of_isFunc hi.1 ha),
          hP.2.2.2.1 _ (zfApp_mem_of_isFunc hi.1 ha) _ hp' _ hiq hap'
            (hP.2.2.2.1 p' hp' p hp (ZFSet.zfApp i q) hiq hp'p hpq)⟩
      obtain ⟨r, hr, hra, hrq⟩ := (hi.compat ha hq).mp haq
      have hirp : ZFSet.pair (ZFSet.zfApp i r) p ∈ leP :=
        hP.2.2.2.1 _ (zfApp_mem_of_isFunc hi.1 hr) _ hp' _ hp
          (hP.2.2.2.1 _ (zfApp_mem_of_isFunc hi.1 hr) _ (zfApp_mem_of_isFunc hi.1 ha) _ hp'
            (hi.2.2.1 a ha r hr hra) hap') hp'p
      have hφ₁r := (ih₁ τ hτ r hr).mpr (hφ₁.mono hP (zfApp_mem_of_isFunc hi.1 hr) hirp)
      have hφ₂r := (ih₂ τ hτ r hr).mp (himp r hr hrq hφ₁r)
      exact ⟨ZFSet.zfApp i r, zfApp_mem_of_isFunc hi.1 hr,
        hP.2.2.2.1 _ (zfApp_mem_of_isFunc hi.1 hr) _ (zfApp_mem_of_isFunc hi.1 ha) _ hp'
          (hi.2.2.1 a ha r hr hra) hap', hφ₂r⟩
    · rintro ⟨_, himp⟩
      refine ⟨hq, fun r hr hrq hφ₁ ↦ ?_⟩
      exact (ih₂ τ hτ r hr).mpr (himp (ZFSet.zfApp i r) (zfApp_mem_of_isFunc hi.1 hr)
        (hi.2.2.1 q hq r hr hrq) ((ih₁ τ hτ r hr).mp hφ₁))
  | @all k ψ ih =>
    intro τ hτ q hq
    have hiq : ZFSet.zfApp i q ∈ pSet := zfApp_mem_of_isFunc hi.1 hq
    rw [forces_all, forces_all]
    refine ⟨fun ⟨_, hall⟩ ↦ ⟨hiq, fun σ ↦ ?_⟩, fun ⟨_, hall⟩ ↦ ⟨hq, fun σ ↦ ?_⟩⟩
    · let σ' := pruneName pSet σ.1
      have hσ'M : σ' ∈ M := (IsZFModel.pruneName_mem_and_def hM hpM).1 σ.1 σ.2
      have hσ'P : IsPName pSet σ' := pruneName_isPName pSet σ.1
      let σQ : M := ⟨iPull qSet pSet leP i σ',
        (IsZFModel.iPull_mem_and_def hM hqM hpM hlePM hiM hi.1).1 σ' hσ'M⟩
      have hσQP : IsPName qSet σQ.1 := isPName_iPull qSet pSet leP i σ'
      let τQ : Fin (k + 1) → M := Fin.snoc τ σQ
      have hsnocP : ∀ i' : Fin (k + 1), IsPName qSet (τQ i').1 := fun i' ↦ by
        induction i' using Fin.lastCases with
        | last => simpa [τQ] using hσQP
        | cast j => simpa [τQ] using hτ j
      have hqψ := (ih τQ hsnocP q hq).mp (hall σQ)
      have hEq1 : ZFSet.ForcesEq pSet leP (ZFSet.zfApp i q) (iPush i σQ.1) σ' :=
        (forcesEq_one_iPush_iPull hP hi σ' hσ'P).mono hP hiq (hP.2.2.2.2 _ hiq)
      have hEq2 : ZFSet.ForcesEq pSet leP (ZFSet.zfApp i q) σ' σ.1 :=
        ZFSet.forcesEq_symm (forcesEq_pruneName hP hiq σ.1)
      have hEqTot : ZFSet.ForcesEq pSet leP (ZFSet.zfApp i q) (iPush i σQ.1) σ.1 :=
        ZFSet.forcesEq_trans hP hEq1 hEq2
      refine Forces.congr_eq hP ψ (fun idx ↦ Fin.lastCases ?_ (fun j ↦ ?_) idx)
        (by simpa [τQ, Fin.snoc] using hqψ)
      · simpa using hEqTot
      · simpa using ZFSet.forcesEq_refl hP hiq (iPush i (τ j).1)
    · let σ' : M := ⟨pruneName qSet σ.1, (IsZFModel.pruneName_mem_and_def hM hqM).1 σ.1 σ.2⟩
      have hσ'P : IsPName qSet σ'.1 := pruneName_isPName qSet σ.1
      let τ' : Fin (k + 1) → M := Fin.snoc τ σ'
      have hsnocP : ∀ i' : Fin (k + 1), IsPName qSet (τ' i').1 := fun i' ↦ by
        induction i' using Fin.lastCases with
        | last => simpa [τ'] using hσ'P
        | cast j => simpa [τ'] using hτ j
      let σP : M := ⟨iPush i σ'.1,
        (IsZFModel.iPush_mem_and_def hM hiM hi.1.isZFPartialFunc).1 _ σ'.2⟩
      have hpψ := hall σP
      have htau_eq : (fun k_1 : Fin (k + 1) ↦ (⟨iPush i (τ' k_1).1,
          (IsZFModel.iPush_mem_and_def hM hiM hi.1.isZFPartialFunc).1 _ (τ' k_1).2⟩ : M)) =
          Fin.snoc (fun j ↦ ⟨iPush i (τ j).1,
            (IsZFModel.iPush_mem_and_def hM hiM hi.1.isZFPartialFunc).1 _ (τ j).2⟩) σP :=
        funext fun idx ↦ by
          induction idx using Fin.lastCases with
          | last => simp [τ', σP]
          | cast j => simp [τ']
      have hqψ := (ih τ' hsnocP q hq).mpr (htau_eq ▸ hpψ)
      refine Forces.congr_eq hQ ψ (fun idx ↦ Fin.lastCases ?_ (fun j ↦ ?_) idx) hqψ
      · simpa [τ'] using ZFSet.forcesEq_symm (forcesEq_pruneName hQ hq σ.1)
      · simpa [τ'] using ZFSet.forcesEq_refl hQ hq (τ j).1

/-- **Theorem `forcinganddensemorphism` (4)** (`L398–400`): syntactic equivalence of the
9-clause forcing relation `PNameForces` along a dense morphism `i : Q → P`. -/
theorem pNameForces_iPush_iff {M : ZFClass.{u}} (hM : M.IsZFModel)
    {qSet leQ oneQ pSet leP oneP i : ZFSet.{u}}
    (hqM : qSet ∈ M) (hpM : pSet ∈ M) (hlePM : leP ∈ M) (hiM : i ∈ M)
    (hQ : ZFSet.IsZFForcingPoset qSet leQ oneQ) (hP : ZFSet.IsZFForcingPoset pSet leP oneP)
    (hi : IsZFDenseMorphism qSet leQ oneQ pSet leP oneP i)
    {n : ℕ} (φ : SetFormula n) (τ : Fin n → M) (hτ : ∀ k : Fin n, IsPName qSet (τ k).1)
    {q : ZFSet.{u}} (hq : q ∈ qSet) :
    PNameForces M qSet leQ q φ τ ↔
      PNameForces M pSet leP (ZFSet.zfApp i q) φ
        (fun k ↦ ⟨iPush i (τ k).1,
          (IsZFModel.iPush_mem_and_def hM hiM hi.1.isZFPartialFunc).1 _ (τ k).2⟩) := by
  rw [pNameForces_iff_forces hM hQ hqM φ τ, pNameForces_iff_forces hM hP hpM φ]
  exact forces_iPush_iff hM hqM hpM hlePM hiM hQ hP hi φ.toBoundedFormula τ hτ q hq

/-- **Theorem `forcinganddensemorphism`** (`main.tex` L390–416): complete four-part comparison
between forcing notions `(qSet, leQ, oneQ)` and `(pSet, leP, oneP)` linked by a dense morphism
`i ∈ M` inside any transitive `ZF` model `M`:
1. Every `Q`-generic filter `H` pushes forward to a `P`-generic filter `G` with `i⁻¹(G) = H` and
   `M[G] = M[H]`.
2. Every `P`-generic filter `G` pulls back to a `Q`-generic filter `H = i⁻¹(G)` recovering `G` via
   upward closure and `M[G] = M[H]`.
3. Every formula `φ` and `Q`-names `ẋ₁, ..., ẋₙ` satisfy
   `q ⊩*_Q φ(ẋ) ↔ i(q) ⊩*_P φ(i_*(ẋ))` for all `q ∈ qSet`. -/
theorem forcingAndDenseMorphism {M : ZFClass.{u}} (hM : M.IsZFModel)
    {qSet leQ oneQ pSet leP oneP i : ZFSet.{u}}
    (hqM : qSet ∈ M) (hleQM : leQ ∈ M) (hpM : pSet ∈ M) (hlePM : leP ∈ M) (hiM : i ∈ M)
    (hQ : ZFSet.IsZFForcingPoset qSet leQ oneQ) (hP : ZFSet.IsZFForcingPoset pSet leP oneP)
    (hi : IsZFDenseMorphism qSet leQ oneQ pSet leP oneP i) :
    (∀ H : Set ZFSet.{u}, M.IsGenericFilter qSet leQ oneQ H →
      let G := {p : ZFSet.{u} | p ∈ pSet ∧ ∃ q ∈ H, ZFSet.pair (ZFSet.zfApp i q) p ∈ leP}
      M.IsGenericFilter pSet leP oneP G ∧
      {q : ZFSet.{u} | q ∈ qSet ∧ ZFSet.zfApp i q ∈ G} = H ∧
      M.genericExtension G = M.genericExtension H) ∧
    (∀ G : Set ZFSet.{u}, M.IsGenericFilter pSet leP oneP G →
      let H := {q : ZFSet.{u} | q ∈ qSet ∧ ZFSet.zfApp i q ∈ G}
      M.IsGenericFilter qSet leQ oneQ H ∧
      G = {p : ZFSet.{u} | p ∈ pSet ∧ ∃ q ∈ H, ZFSet.pair (ZFSet.zfApp i q) p ∈ leP} ∧
      M.genericExtension G = M.genericExtension H) ∧
    (∀ {n : ℕ} (φ : SetFormula n) (τ : Fin n → M),
      (∀ k : Fin n, IsPName qSet (τ k).1) →
      ∀ q ∈ qSet,
        PNameForces M qSet leQ q φ τ ↔
          PNameForces M pSet leP (ZFSet.zfApp i q) φ
            (fun k ↦ ⟨iPush i (τ k).1,
              (IsZFModel.iPush_mem_and_def hM hiM hi.1.isZFPartialFunc).1 _ (τ k).2⟩)) := by
  refine ⟨fun H hH ↦ ?_, fun G hG ↦ ?_, fun φ τ hτ q hq ↦
    pNameForces_iPush_iff hM hqM hpM hlePM hiM hQ hP hi φ τ hτ hq⟩
  · obtain ⟨hG, hpre⟩ := isGenericFilter_image_up hM hqM hleQM hpM hlePM hiM hQ hP hi hH
    exact ⟨hG, hpre, genericExtension_eq_of_denseMorphism hM hqM hpM hlePM hiM hi hH.1 hG.1
      hpre.symm rfl⟩
  · obtain ⟨hH, hup⟩ := eq_image_up_of_isGenericFilter hM hqM hleQM hpM hlePM hiM hQ hP hi hG
    exact ⟨hH, hup, genericExtension_eq_of_denseMorphism hM hqM hpM hlePM hiM hi hH.1 hG.1 rfl
      hup⟩

/-- Intended-domain witness inside `Set.univ`: for any countable transitive `ZF` model `M`
containing `(qSet, leQ, oneQ)` and a dense morphism `i` into `(pSet, leP, oneP)`, the hypotheses
of `forcingAndDenseMorphism` are jointly inhabited (`exists_isGenericFilter_of_countable`) and yield
matching generic extensions `M[G] = M[H]` alongside syntactic forcing preservation. -/
theorem exists_matching_generic_extensions_of_countable {M : ZFClass.{u}} (hMcnt : M.Countable)
    (hM : M.IsZFModel) {qSet leQ oneQ pSet leP oneP i : ZFSet.{u}}
    (hqM : qSet ∈ M) (hleQM : leQ ∈ M) (hpM : pSet ∈ M) (hlePM : leP ∈ M) (hiM : i ∈ M)
    (hQ : ZFSet.IsZFForcingPoset qSet leQ oneQ) (hP : ZFSet.IsZFForcingPoset pSet leP oneP)
    (hi : IsZFDenseMorphism qSet leQ oneQ pSet leP oneP i) :
    ∃ G H : Set ZFSet.{u},
      M.IsGenericFilter pSet leP oneP G ∧
      M.IsGenericFilter qSet leQ oneQ H ∧
      M.genericExtension G = M.genericExtension H := by
  obtain ⟨H, _, hH⟩ := exists_isGenericFilter_of_countable hMcnt hQ hQ.1
  have hth := (forcingAndDenseMorphism hM hqM hleQM hpM hlePM hiM hQ hP hi).1 H hH
  exact ⟨_, H, hth.1, hH, hth.2.2⟩

end DenseTheorem


end Papers.arxiv_2605_26896

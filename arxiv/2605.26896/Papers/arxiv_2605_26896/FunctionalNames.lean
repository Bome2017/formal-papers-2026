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

public import «Papers».arxiv_2605_26896.InternalBooleanAlgebras

/-!
# Functional Names, the Retraction onto $M^{\mathbb{B}}_{fun}$, and Internal $V^{\mathbb{B}}$

First half of Section 3 (`Forcing as Boolean valuation`, L420–533) of Smykalla and Mariano,
*Relating forcing relations* (`arXiv:2605.26896`, dated 2026-05-26):

1. **Functional names (`IsFunctionalName`, `isDef_isFunctionalName`)**:
   hereditarily functional `pSet`-names `M^P_fun` and `M^B_fun` (`Def functionalnamesdef`,
   L442–444), with inclusion `M^B_fun ⊆ M^{B \ {0}}`, check-name membership, and uniform
   definability inside any transitive `ZF` model `M`.
2. **Retraction `r : M^{B \ {0}} → M^B_fun` (`retractName`, `Lemma retractdef`)**:
   recursive merging of duplicate name evaluations via internal suprema (`L447–469`), `M`-closure
   and definability (`IsZFModel.retractName_mem_and_def`), `r ∘ s = id`
   (`retractName_eq_self_of_isFunctionalName`), canonical forcing equality `1 ⊩* ẋ = r(ẋ)`
   (`Lemma` L471–477), and forcing preservation `p ⊩* φ(ẋ) ↔ p ⊩* φ(r(ẋ))`
   (`retractionPreservesForcing`, `Lemma retractionpreservesforcing`, L481–490).
3. **Internal Boolean-valued universe $V^{\mathbb{B}}$ (`vbStage`, `vbZeroFreeStage`)**:
   cumulative hierarchy stages `V_α^B` inside `M` (`Def BooleanvalueinV^B`, L258–268), equivalence
   of `V^{B \ {0}}` with `M^B_fun` (repaired form of `Prop VBandfuncionalnames`, L493–533), and a
   concrete `Bool` witness exhibiting why the original $V^B$ allowing `0 ∈ im(f)` strictly
   contains `M^B_fun` while collapsing via `retractName`.

## Source correspondence

- `main.tex` (`arXiv:2605.26896`, Section 3, L420–533):
  - `Def \ref{functionalnamesdef}` (L442–444): `IsFunctionalName`,
    `isDef_isFunctionalName`.
  - `Lemma \ref{retractdef}` (L447–469): `retractName`,
    `IsZFModel.retractName_mem_and_def`, `retractName_isFunctionalName`,
    `ZFSet.retractName_eq_self_of_isFunctionalName`.
  - `Lemma` (L471–477): `forcesEq_one_retractName`.
  - `Lemma \ref{retractionpreservesforcing}` (L481–490): `retractionPreservesForcing`.
  - `Prop \ref{VBandfuncionalnames}` (L493–533): `vbStage`, `vbZeroFreeStage`,
    `vbZeroFree_iff_isFunctionalName`, `vb_strictly_contains_fun_bool`.
-/

@[expose] public section

namespace Papers.arxiv_2605_26896

open ZFClass ZFSet Forcing

universe u

open scoped Ordinal
open FirstOrder FirstOrder.Language Ordinal

/-! ### 1. Functional Names `M^P_fun` and `M^B_fun` (`Def functionalnamesdef`) -/


/-- Recursive predicate `IsFunctionalName pSet τ`: `τ` is a functional `pSet`-name iff it
is a partial function (`IsZFPartialFunc τ`) and every element of `τ` is a pair `(σ, p)` with
`p ∈ pSet` and `IsFunctionalName pSet σ` (`Def functionalnamesdef`, L442–444). -/
def IsFunctionalName (pSet : ZFSet.{u}) : ZFSet.{u} → Prop :=
  WellFounded.fix (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))) fun τ ih ↦
    IsZFPartialFunc τ ∧
    ∀ z (hz : z ∈ τ), ∃ σ p : ZFSet.{u}, ∃ h : pair σ p = z,
      p ∈ pSet ∧ ih σ (rank_lt_of_pair_mem (h.symm ▸ hz))

/-- Unfolding characterization of `IsFunctionalName`. -/
theorem isFunctionalName_iff {pSet τ : ZFSet.{u}} :
    IsFunctionalName pSet τ ↔
      IsZFPartialFunc τ ∧
      ∀ z ∈ τ, ∃ σ p : ZFSet.{u}, z = pair σ p ∧ p ∈ pSet ∧ IsFunctionalName pSet σ := by
  conv_lhs => rw [IsFunctionalName, WellFounded.fix_eq]
  refine and_congr_right fun _ ↦ forall₂_congr fun z hz ↦ ?_
  constructor
  · rintro ⟨σ, p, rfl, hp, hσ⟩
    exact ⟨σ, p, rfl, hp, hσ⟩
  · rintro ⟨σ, p, rfl, hp, hσ⟩
    exact ⟨σ, p, rfl, hp, hσ⟩

/-- Every functional `pSet`-name is a partial function. -/
theorem IsFunctionalName.isZFPartialFunc {pSet τ : ZFSet.{u}}
    (hτ : IsFunctionalName pSet τ) : IsZFPartialFunc τ :=
  (isFunctionalName_iff.mp hτ).1

/-- Every functional `pSet`-name is in particular a `pSet`-name. -/
theorem IsFunctionalName.isPName {pSet τ : ZFSet.{u}}
    (hτ : IsFunctionalName pSet τ) : IsPName pSet τ := by
  induction τ using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
  | h τ ih =>
    rw [isFunctionalName_iff] at hτ
    rw [isPName_iff]
    intro z hz
    obtain ⟨σ, p, rfl, hp, hσ⟩ := hτ.2 z hz
    exact ⟨σ, p, rfl, hp, ih σ (rank_lt_of_pair_mem hz) hσ⟩

/-- Characterization of `IsFunctionalName` in terms of `IsPName` and `nameDom`. -/
theorem isFunctionalName_iff_isPName_and {pSet τ : ZFSet.{u}} :
    IsFunctionalName pSet τ ↔
      IsPName pSet τ ∧ IsZFPartialFunc τ ∧ ∀ σ ∈ nameDom τ, IsFunctionalName pSet σ := by
  refine ⟨fun hτ ↦ ⟨hτ.isPName, hτ.isZFPartialFunc, fun σ hσ ↦ ?_⟩, ?_⟩
  · obtain ⟨p, hp⟩ := mem_nameDom_iff.mp hσ
    obtain ⟨σ', p', heq, _, hσ'⟩ := (isFunctionalName_iff.mp hτ).2 (pair σ p) hp
    obtain ⟨rfl, _⟩ := pair_injective heq
    exact hσ'
  · rintro ⟨hpn, hpf, hdom⟩
    rw [isFunctionalName_iff]
    refine ⟨hpf, fun z hz ↦ ?_⟩
    obtain ⟨σ, p, rfl, hp, _⟩ := (isPName_iff.mp hpn) z hz
    exact ⟨σ, p, rfl, hp, hdom σ (mem_nameDom_iff.mpr ⟨p, hz⟩)⟩

/-- Monotonicity of `IsFunctionalName` in the underlying forcing poset `pSet`. -/
theorem IsFunctionalName.mono {pSet₁ pSet₂ τ : ZFSet.{u}} (hsub : pSet₁ ⊆ pSet₂)
    (hτ : IsFunctionalName pSet₁ τ) : IsFunctionalName pSet₂ τ := by
  induction τ using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
  | h τ ih =>
    rw [isFunctionalName_iff] at hτ ⊢
    refine ⟨hτ.1, fun z hz ↦ ?_⟩
    obtain ⟨σ, p, rfl, hp, hσ⟩ := hτ.2 z hz
    exact ⟨σ, p, rfl, hsub hp, ih σ (rank_lt_of_pair_mem hz) hσ⟩

/-- Every canonical check-name `checkName one x` is a functional `pSet`-name whenever
`one ∈ pSet`. -/
theorem checkName_isFunctionalName {pSet one : ZFSet.{u}} (hone : one ∈ pSet) (x : ZFSet.{u}) :
    IsFunctionalName pSet (checkName one x) := by
  induction x using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
  | h x ih =>
    rw [isFunctionalName_iff]
    refine ⟨⟨fun z hz ↦ ?_, fun a b₁ b₂ h1 h2 ↦ ?_⟩, fun z hz ↦ ?_⟩
    · obtain ⟨y, _, rfl⟩ := mem_checkName_iff.mp hz
      exact ⟨checkName one y, one, rfl⟩
    · obtain ⟨y₁, _, heq1⟩ := mem_checkName_iff.mp h1
      obtain ⟨y₂, _, heq2⟩ := mem_checkName_iff.mp h2
      exact (pair_injective heq1).2.trans (pair_injective heq2).2.symm
    · obtain ⟨y, hy, rfl⟩ := mem_checkName_iff.mp hz
      exact ⟨checkName one y, one, rfl, hone, ih y (rank_lt_of_mem hy)⟩



/-- Uniform definability of `ZFSet.IsZFPartialFunc` inside any transitive `ZF` model `M`. -/
theorem isDef_isZFPartialFunc {M : ZFClass.{u}} (hM : M.IsZFModel) :
    IsDef M 1 (fun xs ↦ ZFSet.IsZFPartialFunc (xs 0).1) := by
  let htr := hM.isTransitiveClass
  have hdPair := zfDef_isPair.toIsDef hM
  have hdPM := zfDef_pairMem.toIsDef hM
  refine IsDef.congr (fun xs ↦ ?_) <|
    (IsDef.all ((IsDef.of_mem 0 1).imp (IsDef.ex (IsDef.ex (hdPair.relabel ![1, 0, 2]))))).and <|
    IsDef.all (IsDef.all (IsDef.all <|
      ((hdPM.relabel ![2, 1, 3]).and (hdPM.relabel ![2, 0, 3])).imp (IsDef.of_eq 1 0)))
  simp only [ZFSet.IsZFPartialFunc, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · rintro ⟨hpairs, huniq⟩
    refine ⟨fun p hp ↦ ?_, fun a b₁ b₂ ⟨h1, h2⟩ ↦ ?_⟩
    · obtain ⟨a, b, hab⟩ := hpairs p hp
      exact ⟨⟨a, pair_left_mem_of_isTransitive htr (htr.mem_of_mem (xs 0).2 (hab ▸ hp))⟩,
        ⟨b, pair_right_mem_of_isTransitive htr (htr.mem_of_mem (xs 0).2 (hab ▸ hp))⟩, hab⟩
    · exact huniq a.1 b₁.1 b₂.1 h1 h2
  · rintro ⟨hpairs, huniq⟩
    refine ⟨fun p hp ↦ ?_, fun a b₁ b₂ h1 h2 ↦ ?_⟩
    · obtain ⟨a, b, hab⟩ := hpairs ⟨p, htr.mem_of_mem (xs 0).2 hp⟩ hp
      exact ⟨a.1, b.1, hab⟩
    · exact huniq ⟨a, pair_left_mem_of_isTransitive htr (htr.mem_of_mem (xs 0).2 h1)⟩
        ⟨b₁, pair_right_mem_of_isTransitive htr (htr.mem_of_mem (xs 0).2 h1)⟩
        ⟨b₂, pair_right_mem_of_isTransitive htr (htr.mem_of_mem (xs 0).2 h2)⟩ ⟨h1, h2⟩

private def IsFunctionalNameTable (pSet T E : ZFSet.{u}) : Prop :=
  T.IsTransitive ∧ E ⊆ T ∧
  ∀ x ∈ T, x ∈ E ↔
    ZFSet.IsZFPartialFunc x ∧ ∀ z ∈ x, ∃ σ p, z = ZFSet.pair σ p ∧ p ∈ pSet ∧ σ ∈ E

private lemma isFunctionalNameTable_sound {pSet T E : ZFSet.{u}}
    (htab : IsFunctionalNameTable pSet T E) :
    ∀ x ∈ T, x ∈ E ↔ IsFunctionalName pSet x := by
  intro x
  induction x using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
  | h x ih =>
    intro hx
    rw [htab.2.2 x hx, isFunctionalName_iff]
    refine and_congr_right fun _ ↦ forall₂_congr fun z hz ↦
      exists_congr fun σ ↦ exists_congr fun p ↦ and_congr_right fun heq ↦
      and_congr_right fun _ ↦ ?_
    exact ih σ (ZFSet.rank_lt_of_pair_mem (heq ▸ hz))
      (ZFClass.pair_left_mem_of_isTransitive htab.1 (htab.1.mem_trans (heq ▸ hz) hx))

/-- Uniform definability of `IsFunctionalName pSet x` in any transitive `ZF` model `M`
containing `pSet`. -/
theorem isDef_isFunctionalName {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet : ZFSet.{u}} (hpM : pSet ∈ M) :
    IsDef M 1 (fun xs ↦ IsFunctionalName pSet (xs 0).1) := by
  let htr := hM.isTransitiveClass
  have hdPair := zfDef_isPair.toIsDef hM
  have hdPF := isDef_isZFPartialFunc hM
  have hdStep : IsDef M 2 (fun xs ↦ ZFSet.IsZFPartialFunc (xs 1).1 ∧
      ∀ z ∈ (xs 1).1, ∃ σ p : M, z = ZFSet.pair σ.1 p.1 ∧ p.1 ∈ pSet ∧ σ.1 ∈ (xs 0).1) :=
    IsDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact and_congr_right fun _ ↦
        ⟨fun h z hz ↦ h z.1 hz, fun h z hz ↦ h ⟨z, htr.mem_of_mem (xs 1).2 hz⟩ hz⟩) <|
      (hdPF.relabel ![1]).and
        (IsDef.all ((IsDef.of_mem 0 2).imp (IsDef.ex (IsDef.ex <|
          (hdPair.relabel ![1, 0, 2]).and ((IsDef.of_mem_const 0 ⟨pSet, hpM⟩).and
            (IsDef.of_mem 1 3))))))
  have hdTab : IsDef M 2 (fun xs ↦ IsFunctionalNameTable pSet (xs 0).1 (xs 1).1) :=
    IsDef.congr (fun xs ↦ by
      simp only [IsFunctionalNameTable, Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
        ⟨fun h x hx ↦ (h x.1 hx).trans (and_congr_right fun _ ↦
            forall₂_congr fun z hzx ↦ ?_),
         fun h x hx ↦ (h ⟨x, htr.mem_of_mem (xs 0).2 hx⟩ hx).trans
           (and_congr_right fun _ ↦ forall₂_congr fun z hzx ↦ ?_)⟩
      · constructor
        · rintro ⟨σ, p, hz, hp, hσ⟩
          exact ⟨⟨σ, pair_left_mem_of_isTransitive htr (htr.mem_of_mem x.2 (hz ▸ hzx))⟩,
            ⟨p, pair_right_mem_of_isTransitive htr (htr.mem_of_mem x.2 (hz ▸ hzx))⟩, hz, hp, hσ⟩
        · rintro ⟨σ, p, hz, hp, hσ⟩
          exact ⟨σ.1, p.1, hz, hp, hσ⟩
      · constructor
        · rintro ⟨σ, p, hz, hp, hσ⟩
          exact ⟨σ.1, p.1, hz, hp, hσ⟩
        · rintro ⟨σ, p, hz, hp, hσ⟩
          exact ⟨⟨σ, pair_left_mem_of_isTransitive htr
              (htr.mem_of_mem (htr.mem_of_mem (xs 0).2 hx) (hz ▸ hzx))⟩,
            ⟨p, pair_right_mem_of_isTransitive htr
              (htr.mem_of_mem (htr.mem_of_mem (xs 0).2 hx) (hz ▸ hzx))⟩, hz, hp, hσ⟩) <|
      (zfDef_isTrans.toIsDef hM).relabel ![0] |>.and <|
      ((zfDef_sub.toIsDef hM).relabel ![1, 0]).and <|
      IsDef.all ((IsDef.of_mem 0 1).imp ((IsDef.of_mem 0 2).iff (hdStep.relabel ![2, 0])))
  refine IsDef.congr (fun xs ↦ ?_)
    (IsDef.ex (IsDef.ex ((IsDef.of_mem 2 1).and ((hdTab.relabel ![1, 0]).and (IsDef.of_mem 2 0)))))
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · intro hfn
    let T := (insert (xs 0).1 (xs 0).1.transitiveClosure)
    have hTM : T ∈ M := (hM.insert_transitiveClosure_mem (xs 0).2).1
    have hTtr : T.IsTransitive := isTransitive_insert_tc (xs 0).1
    let Pow := T.powerset.sep (· ∈ M)
    have hPowM : Pow ∈ M := hM.satisfiesPowerset T hTM
    let Closed (X : ZFSet.{u}) : Prop :=
      ∀ x ∈ T, (ZFSet.IsZFPartialFunc x ∧
        ∀ z ∈ x, ∃ σ p : M, z = ZFSet.pair σ.1 p.1 ∧ p.1 ∈ pSet ∧ σ.1 ∈ X) → x ∈ X
    let 𝒞 := Pow.sep Closed
    have h𝒞M : 𝒞 ∈ M :=
      (IsDef.all_mem htr ⟨T, hTM⟩ ((hdStep.relabel ![1, 0]).imp (IsDef.of_mem 0 1))).sep_mem
        htr hM.satisfiesComprehension hPowM
    let E₀ := T.sep fun x ↦ ∀ X ∈ 𝒞, x ∈ X
    have hE₀M : E₀ ∈ M :=
      (IsDef.all_mem htr ⟨𝒞, h𝒞M⟩ (IsDef.of_mem 1 0)).sep_mem htr hM.satisfiesComprehension hTM
    let ΦE₀ := T.sep fun x ↦ ZFSet.IsZFPartialFunc x ∧
      ∀ z ∈ x, ∃ σ p : M, z = ZFSet.pair σ.1 p.1 ∧ p.1 ∈ pSet ∧ σ.1 ∈ E₀
    have hΦM : ΦE₀ ∈ M :=
      (IsDef.sep_mem htr hM.satisfiesComprehension hTM
        (P := fun x : ZFSet.{u} ↦ ZFSet.IsZFPartialFunc x ∧
          ∀ z ∈ x, ∃ σ p : M, z = ZFSet.pair σ.1 p.1 ∧ p.1 ∈ pSet ∧ σ.1 ∈ E₀)
        ((hdStep.fix ⟨E₀, hE₀M⟩).congr fun _ ↦ by
          simp only [Matrix.cons_val_zero, Matrix.cons_val]))
    have hstep_mono : ∀ {A B : ZFSet.{u}}, A ⊆ B → ∀ x : ZFSet.{u},
        (ZFSet.IsZFPartialFunc x ∧
          ∀ z ∈ x, ∃ σ p : M, z = ZFSet.pair σ.1 p.1 ∧ p.1 ∈ pSet ∧ σ.1 ∈ A) →
        (ZFSet.IsZFPartialFunc x ∧
          ∀ z ∈ x, ∃ σ p : M, z = ZFSet.pair σ.1 p.1 ∧ p.1 ∈ pSet ∧ σ.1 ∈ B) :=
      fun hAB _ ⟨hpf, h⟩ ↦ ⟨hpf, fun z hz ↦
        let ⟨σ, p, heq, hp, hσ⟩ := h z hz; ⟨σ, p, heq, hp, hAB hσ⟩⟩
    have hΦsub : ΦE₀ ⊆ E₀ := fun x hx ↦ by
      obtain ⟨hxT, hst⟩ := ZFSet.mem_sep.mp hx
      refine ZFSet.mem_sep.mpr ⟨hxT, fun X hX ↦ ?_⟩
      have hEX : E₀ ⊆ X := fun y hy ↦ (ZFSet.mem_sep.mp hy).2 X hX
      exact (ZFSet.mem_sep.mp hX).2 x hxT (hstep_mono hEX x hst)
    have hΦ𝒞 : ΦE₀ ∈ 𝒞 := ZFSet.mem_sep.mpr
      ⟨ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr ZFSet.sep_subset, hΦM⟩,
        fun x hxT hst ↦ ZFSet.mem_sep.mpr ⟨hxT, hstep_mono hΦsub x hst⟩⟩
    have hE₀sub : E₀ ⊆ ΦE₀ := fun x hx ↦ (ZFSet.mem_sep.mp hx).2 ΦE₀ hΦ𝒞
    have htab : IsFunctionalNameTable pSet T E₀ := ⟨hTtr, ZFSet.sep_subset, fun x hxT ↦ by
      constructor
      · intro hxE
        obtain ⟨hpf, hst⟩ := (ZFSet.mem_sep.mp (hE₀sub hxE)).2
        refine ⟨hpf, fun z hz ↦ ?_⟩
        obtain ⟨σ, p, heq, hp, hσ⟩ := hst z hz
        exact ⟨σ.1, p.1, heq, hp, hσ⟩
      · rintro ⟨hpf, hst⟩
        refine hΦsub (ZFSet.mem_sep.mpr ⟨hxT, hpf, fun z hz ↦ ?_⟩)
        obtain ⟨σ, p, heq, hp, hσ⟩ := hst z hz
        have hσM := pair_left_mem_of_isTransitive htr
          (htr.mem_of_mem (htr.mem_of_mem hTM hxT) (heq ▸ hz))
        have hpM' := pair_right_mem_of_isTransitive htr
          (htr.mem_of_mem (htr.mem_of_mem hTM hxT) (heq ▸ hz))
        exact ⟨⟨σ, hσM⟩, ⟨p, hpM'⟩, heq, hp, hσ⟩⟩
    have hxT : (xs 0).1 ∈ T := ZFSet.mem_insert_iff.mpr (.inl rfl)
    exact ⟨⟨T, hTM⟩, ⟨E₀, hE₀M⟩, hxT, htab, (isFunctionalNameTable_sound htab _ hxT).mpr hfn⟩
  · rintro ⟨E, T, hxT, htab, hxE⟩
    exact (isFunctionalNameTable_sound htab _ hxT).mp hxE


/-! ### 2. Retraction `r : M^{B \ {0}} → M^B_fun` (`Lemma retractdef`) -/


private lemma mem_sUnion_sUnion_of_pair_mem {a b τ : ZFSet.{u}} (h : pair a b ∈ τ) :
    a ∈ τ.sUnion.sUnion :=
  mem_sUnion.mpr ⟨{a}, mem_sUnion.mpr ⟨pair a b, h, mem_insert _ _⟩, mem_singleton.mpr rfl⟩

/-- Recursive retraction `r : M^{B \ {0}} → M^B_fun` (`Lemma retractdef`, L447–469) merging
elements whose images under `r` collide via internal suprema `bSup`. -/
noncomputable def retractName (bSet leB bZero : ZFSet.{u}) : ZFSet.{u} → ZFSet.{u} :=
  WellFounded.fix (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))) fun τ ih ↦
    ZFSet.iUnion fun z : τ ↦ by
      classical
      exact if h : ∃ sp : ZFSet.{u} × ZFSet.{u},
          sp.2 ∈ bPoset bSet bZero ∧ pair sp.1 sp.2 = z.1 then
        let σ := (Classical.choose h).1
        let hσ := rank_lt_of_pair_mem ((Classical.choose_spec h).2 ▸ z.2)
        {pair (ih σ hσ)
          (bSup bSet leB bZero
            ((bPoset bSet bZero).sep fun p ↦
              ∃ w : τ.sUnion.sUnion, ∃ hw : pair w.1 p ∈ τ,
                ih w.1 (rank_lt_of_pair_mem hw) = ih σ hσ))}
      else ∅

/-- Membership characterization of `retractName`. -/
theorem mem_retractName_iff {bSet leB bZero τ y : ZFSet.{u}} :
    y ∈ retractName bSet leB bZero τ ↔
      ∃ σ : ZFSet.{u}, ∃ p₀ ∈ bPoset bSet bZero, pair σ p₀ ∈ τ ∧
        y = pair (retractName bSet leB bZero σ)
          (bSup bSet leB bZero
            ((bPoset bSet bZero).sep fun p ↦
              ∃ z : ZFSet.{u}, pair z p ∈ τ ∧
                retractName bSet leB bZero z = retractName bSet leB bZero σ)) := by
  classical
  conv_lhs => rw [retractName, WellFounded.fix_eq]
  simp only [mem_iUnion]
  have hsepEq : ∀ σ : ZFSet.{u},
      (bPoset bSet bZero).sep (fun p ↦
        ∃ w : τ.sUnion.sUnion, ∃ _ : pair w.1 p ∈ τ,
          retractName bSet leB bZero w.1 = retractName bSet leB bZero σ) =
      (bPoset bSet bZero).sep (fun p ↦
        ∃ z : ZFSet.{u}, pair z p ∈ τ ∧
          retractName bSet leB bZero z = retractName bSet leB bZero σ) := by
    intro σ; ext p; simp only [mem_sep]
    exact and_congr_right fun _ ↦
      ⟨fun ⟨w, hw, heq⟩ ↦ ⟨w.1, hw, heq⟩,
       fun ⟨z, hz, heq⟩ ↦ ⟨⟨z, mem_sUnion_sUnion_of_pair_mem hz⟩, hz, heq⟩⟩
  refine ⟨fun ⟨⟨z, hz⟩, hy⟩ ↦ ?_, fun ⟨σ, p₀, hp₀, hmem, hy⟩ ↦ ?_⟩
  · split_ifs at hy with h
    · have hs := Classical.choose_spec h
      refine ⟨(Classical.choose h).1, (Classical.choose h).2, hs.1, hs.2.symm ▸ hz, ?_⟩
      have hy' := mem_singleton.mp hy
      change y = pair (retractName bSet leB bZero (Classical.choose h).1)
        (bSup bSet leB bZero ((bPoset bSet bZero).sep fun p ↦
          ∃ w : τ.sUnion.sUnion, ∃ _ : pair w.1 p ∈ τ,
            retractName bSet leB bZero w.1 = retractName bSet leB bZero (Classical.choose h).1))
        at hy'
      rw [hy', hsepEq]
    · exact (notMem_empty _ hy).elim
  · refine ⟨⟨pair σ p₀, hmem⟩, ?_⟩
    have hex : ∃ sp : ZFSet.{u} × ZFSet.{u},
        sp.2 ∈ bPoset bSet bZero ∧ pair sp.1 sp.2 = pair σ p₀ := ⟨(σ, p₀), hp₀, rfl⟩
    simp only [hex, ↓reduceDIte, mem_singleton]
    have hσeq : (Classical.choose hex).1 = σ := (pair_injective (Classical.choose_spec hex).2).1
    change y = pair (retractName bSet leB bZero (Classical.choose hex).1)
      (bSup bSet leB bZero ((bPoset bSet bZero).sep fun p ↦
        ∃ w : τ.sUnion.sUnion, ∃ _ : pair w.1 p ∈ τ,
          retractName bSet leB bZero w.1 = retractName bSet leB bZero (Classical.choose hex).1))
    rw [hy, hσeq, hsepEq]



/-- Singleton supremum law in any internal `M`-CBA: `bSup bSet leB bZero {a} = a` for `a ∈ bSet`.
-/
theorem IsModelCBA.bSup_singleton {M : ZFClass.{u}} {bSet leB bZero bOne : ZFSet.{u}}
    (hB : IsModelCBA M bSet leB bZero bOne) {a : ZFSet.{u}} (ha : a ∈ bSet) :
    bSup bSet leB bZero ({a} : ZFSet.{u}) = a := by
  refine bSup_eq_of_isModelLUB hB ⟨ha, fun x hx ↦ ?_, fun u _ hle ↦ ?_⟩
  · rw [ZFSet.mem_singleton.mp hx]
    exact hB.2.2.2.2.1.2.2.1 a ha
  · exact hle a (ZFSet.mem_singleton.mpr rfl)

/-- Internal membership and definability of `retractName` inside any transitive `ZF` model
`M` containing an `M`-CBA `(bSet, leB, bZero, bOne)`. -/
theorem IsZFModel.retractName_mem_and_def {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne) :
    (∀ τ ∈ M, retractName bSet leB bZero τ ∈ M) ∧
    IsDef M 2 (fun xs ↦ (xs 1).1 = retractName bSet leB bZero (xs 0).1) := by
  let htr := hM.isTransitiveClass
  let hrud := hM.isRudimentaryClosed
  let BPos := bPoset bSet bZero
  obtain ⟨hbpM, _⟩ := hB.bPoset_mem hM
  have hbSetM : bSet ∈ M := hB.1
  have hleM : leB ∈ M := hB.2.1
  have hdPair := zfDef_isPair.toIsDef hM
  have hdPM := zfDef_pairMem.toIsDef hM
  let HasMem (u g σ' p : ZFSet.{u}) : Prop :=
    ∃ z : ZFSet.{u}, ZFSet.pair z p ∈ u ∧ ZFSet.pair z σ' ∈ g
  have hdHasMem : IsDef M 4 fun xs ↦ HasMem (xs 0).1 (xs 1).1 (xs 2).1 (xs 3).1 :=
    IsDef.congr (fun xs ↦ by
      simp only [HasMem, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      constructor
      · rintro ⟨z, hzp, hzσ⟩
        exact ⟨⟨z, pair_left_mem_of_isTransitive htr (htr.mem_of_mem (xs 0).2 hzp)⟩, hzp, hzσ⟩
      · rintro ⟨z, hzp, hzσ⟩
        exact ⟨z.1, hzp, hzσ⟩) <|
      IsDef.ex ((hdPM.relabel ![0, 4, 1]).and (hdPM.relabel ![0, 3, 2]))
  let IsLUBStep (u g σ' s : ZFSet.{u}) : Prop :=
    s ∈ bSet ∧
    (∀ p ∈ BPos, HasMem u g σ' p → ZFSet.pair p s ∈ leB) ∧
    ∀ v ∈ bSet, (∀ p ∈ BPos, HasMem u g σ' p → ZFSet.pair p v ∈ leB) → ZFSet.pair s v ∈ leB
  have hdLUB : IsDef M 4 fun xs ↦ IsLUBStep (xs 0).1 (xs 1).1 (xs 2).1 (xs 3).1 :=
    IsDef.congr (fun xs ↦ by
      simp only [IsLUBStep]
      refine and_congr_right fun _ ↦ and_congr ?_ ?_
      · exact ⟨fun h p hp ↦ h p.1 hp, fun h p hp ↦ h ⟨p, htr.mem_of_mem hbpM hp⟩ hp⟩
      · refine ⟨fun h v hv hvle ↦ h v.1 hv fun p hp ↦ hvle ⟨p, htr.mem_of_mem hbpM hp⟩ hp,
          fun h v hv hvle ↦ h ⟨v, htr.mem_of_mem hbSetM hv⟩ hv fun p hp ↦ hvle p.1 hp⟩) <|
      (IsDef.of_mem_const 3 ⟨bSet, hbSetM⟩).and <|
      (IsDef.all ((IsDef.of_mem_const 0 ⟨BPos, hbpM⟩).imp
        ((hdHasMem.relabel ![1, 2, 3, 0]).imp
          (isDef_pairMem_const hM ⟨leB, hleM⟩ 0 4)))).and <|
      (IsDef.all ((IsDef.of_mem_const 0 ⟨bSet, hbSetM⟩).imp
        ((IsDef.all ((IsDef.of_mem_const 0 ⟨BPos, hbpM⟩).imp
          ((hdHasMem.relabel ![2, 3, 4, 0]).imp
            (isDef_pairMem_const hM ⟨leB, hleM⟩ 0 1)))).imp
          (isDef_pairMem_const hM ⟨leB, hleM⟩ 4 0))))
  let Q : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop := fun u g w ↦
    ∃ σ p₀ σ' s : ZFSet.{u}, p₀ ∈ BPos ∧ ZFSet.pair σ p₀ ∈ u ∧
      ZFSet.pair σ σ' ∈ g ∧ IsLUBStep u g σ' s ∧ w = ZFSet.pair σ' s
  have hQdef : IsDef M 3 fun xs ↦ Q (xs 0).1 (xs 1).1 (xs 2).1 :=
    IsDef.congr (fun xs ↦ by
      simp only [Q, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      constructor
      · rintro ⟨σ, p₀, σ', s, hp₀, hσp, hpair, hlub, hw⟩
        exact ⟨⟨σ, pair_left_mem_of_isTransitive htr (htr.mem_of_mem (xs 0).2 hσp)⟩,
          ⟨p₀, htr.mem_of_mem hbpM hp₀⟩,
          ⟨σ', pair_right_mem_of_isTransitive htr (htr.mem_of_mem (xs 1).2 hpair)⟩,
          ⟨s, htr.mem_of_mem hbSetM hlub.1⟩, hp₀, hσp, hpair, hlub, hw⟩
      · rintro ⟨σ, p₀, σ', s, hp₀, hσp, hpair, hlub, hw⟩
        exact ⟨σ.1, p₀.1, σ'.1, s.1, hp₀, hσp, hpair, hlub, hw⟩) <|
    IsDef.ex (IsDef.ex (IsDef.ex (IsDef.ex <|
      (IsDef.of_mem_const 2 ⟨BPos, hbpM⟩).and <|
      (hdPM.relabel ![3, 2, 4]).and <|
      (hdPM.relabel ![3, 1, 5]).and <|
      (hdLUB.relabel ![4, 5, 1, 0]).and <|
      (hdPair.relabel ![1, 0, 6]))))
  let B : ZFSet.{u} → ZFSet.{u} := fun g ↦ g.sUnion.sUnion.prod bSet
  have hBmem : ∀ g ∈ M, B g ∈ M := fun g hg ↦
    hrud.prod_mem (hrud.sUnion_mem (hrud.sUnion_mem hg)) hbSetM
  let step : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} := fun u g ↦ (B g).sep (Q u g)
  have hbound : ∀ u g w, Q u g w → w ∈ B g := by
    rintro _ _ _ ⟨_, _, _, _, _, _, hpair, hlub, rfl⟩
    exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.right_mem_sUnion_sUnion hpair, hlub.1⟩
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
  obtain ⟨hwfMem, hwfDef⟩ := hM.wfRecStep_mem_and_def hstepMem hstepDef
  have hrecEq : ∀ τ : ZFSet.{u}, τ ∈ M → wfRecStep step τ = retractName bSet leB bZero τ := by
    intro τ
    induction τ using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
    | h τ ih =>
      intro hτM
      let g := ZFSet.iUnion fun y : τ.transitiveClosure ↦ {ZFSet.pair y.1 (wfRecStep step y.1)}
      have hpair_iff : ∀ z s', ZFSet.pair z s' ∈ g ↔
          z ∈ τ.transitiveClosure ∧ s' = wfRecStep step z := by
        intro z s'
        simp only [g, ZFSet.mem_iUnion, ZFSet.mem_singleton]
        constructor
        · rintro ⟨⟨y, hy⟩, heq⟩
          obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective heq
          exact ⟨hy, rfl⟩
        · rintro ⟨hz, rfl⟩
          exact ⟨⟨z, hz⟩, rfl⟩
      have hpair_ret_iff : ∀ z p, ZFSet.pair z p ∈ τ → ∀ σ',
          (ZFSet.pair z σ' ∈ g ↔ σ' = retractName bSet leB bZero z) := by
        intro z p hzp σ'
        have hztc : z ∈ τ.transitiveClosure :=
          (ZFSet.isTransitive_transitiveClosure τ).mem_trans (ZFSet.mem_singleton.mpr rfl) <|
            (ZFSet.isTransitive_transitiveClosure τ).mem_trans (ZFSet.mem_insert _ _)
              (ZFSet.subset_transitiveClosure τ hzp)
        have hzM : z ∈ M := htr.mem_of_mem (hM.transitiveClosure_mem hτM) hztc
        rw [hpair_iff, and_iff_right hztc, ih z (ZFSet.rank_lt_of_pair_mem hzp) hzM]
      rw [wfRecStep_eq]; ext w; rw [mem_retractName_iff]
      simp only [step, Q, B, ZFSet.mem_sep]
      constructor
      · rintro ⟨_, σ, p₀, σ', s, hp₀, hσp, hpair, hlub, rfl⟩
        have hσ'eq : σ' = retractName bSet leB bZero σ :=
          (hpair_ret_iff σ p₀ hσp σ').mp hpair
        let S := BPos.sep fun p ↦ ∃ z : ZFSet.{u}, ZFSet.pair z p ∈ τ ∧
          retractName bSet leB bZero z = retractName bSet leB bZero σ
        have hlub' : IsModelLUB bSet leB S s := by
          refine ⟨hlub.1, fun p hp ↦ ?_, fun v hv hvle ↦ ?_⟩
          · obtain ⟨hpB, z, hzp, hzEq⟩ := ZFSet.mem_sep.mp hp
            exact hlub.2.1 p hpB
              ⟨z, hzp, (hpair_ret_iff z p hzp σ').mpr (hσ'eq.trans hzEq.symm)⟩
          · refine hlub.2.2 v hv fun p hpB ⟨z, hzp, hzg⟩ ↦
              hvle p (ZFSet.mem_sep.mpr ⟨hpB, z, hzp, ?_⟩)
            exact ((hpair_ret_iff z p hzp σ').mp hzg).symm.trans hσ'eq
        exact ⟨σ, p₀, hp₀, hσp, by rw [hσ'eq, bSup_eq_of_isModelLUB hB hlub']⟩
      · rintro ⟨σ, p₀, hp₀, hσp, rfl⟩
        have hσM : σ ∈ M := pair_left_mem_of_isTransitive htr (htr.mem_of_mem hτM hσp)
        have hσtc : σ ∈ τ.transitiveClosure :=
          (ZFSet.isTransitive_transitiveClosure τ).mem_trans (ZFSet.mem_singleton.mpr rfl) <|
            (ZFSet.isTransitive_transitiveClosure τ).mem_trans (ZFSet.mem_insert _ _)
              (ZFSet.subset_transitiveClosure τ hσp)
        have hrσ_eq : wfRecStep step σ = retractName bSet leB bZero σ :=
          ih σ (ZFSet.rank_lt_of_pair_mem hσp) hσM
        have hrσM : retractName bSet leB bZero σ ∈ M := hrσ_eq ▸ hwfMem σ hσM
        let rσ := retractName bSet leB bZero σ
        let S := BPos.sep fun p ↦ ∃ z : ZFSet.{u}, ZFSet.pair z p ∈ τ ∧
          retractName bSet leB bZero z = rσ
        have hSM : S ∈ M := by
          have hS_eq : S = BPos.sep fun p ↦ ∃ z : ZFSet.{u}, ZFSet.pair z p ∈ τ ∧
              wfRecStep step z = rσ := by
            ext p; simp only [S, ZFSet.mem_sep]
            refine and_congr_right fun _ ↦ exists_congr fun z ↦ and_congr_right fun hzp ↦ ?_
            have hzM : z ∈ M := pair_left_mem_of_isTransitive htr (htr.mem_of_mem hτM hzp)
            rw [ih z (ZFSet.rank_lt_of_pair_mem hzp) hzM]
          rw [hS_eq]
          have hdZp : IsDef M 2 fun xs ↦ ZFSet.pair (xs 0).1 (xs 1).1 ∈ τ :=
            (hdPM.relabel ![1, 2, 0]).fix ⟨τ, hτM⟩
          have hdWf : IsDef M 1 fun xs ↦ wfRecStep step (xs 0).1 = rσ :=
            ((hwfDef.relabel ![1, 0]).fix ⟨rσ, hrσM⟩).congr fun _ ↦ by
              simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]
          have hdS : IsDef M 1 fun xs ↦
              ∃ z : ZFSet.{u}, ZFSet.pair z (xs 0).1 ∈ τ ∧ wfRecStep step z = rσ :=
            (IsDef.ex (hdZp.and (hdWf.relabel ![0]))).congr fun _ ↦
              ⟨fun ⟨z, hzp, heq⟩ ↦ ⟨⟨z, pair_left_mem_of_isTransitive htr
                  (htr.mem_of_mem hτM hzp)⟩, hzp, heq⟩,
               fun ⟨z, hzp, heq⟩ ↦ ⟨z.1, hzp, heq⟩⟩
          exact hdS.sep_mem htr hM.satisfiesComprehension hbpM
        have hSsub : S ⊆ bSet := ZFSet.sep_subset.trans ZFSet.sep_subset
        have hlub : IsModelLUB bSet leB S (bSup bSet leB bZero S) := isModelLUB_bSup hB hSM hSsub
        have hpair : ZFSet.pair σ rσ ∈ g := (hpair_iff σ rσ).mpr ⟨hσtc, hrσ_eq.symm⟩
        have hlubStep : IsLUBStep τ g rσ (bSup bSet leB bZero S) := by
          refine ⟨hlub.1, fun p hpB ⟨z, hzp, hzg⟩ ↦ ?_, fun v hv hvle ↦ ?_⟩
          · exact hlub.2.1 p (ZFSet.mem_sep.mpr
              ⟨hpB, z, hzp, ((hpair_ret_iff z p hzp rσ).mp hzg).symm⟩)
          · refine hlub.2.2 v hv fun p hpS ↦ ?_
            obtain ⟨hpB, z, hzp, hzEq⟩ := ZFSet.mem_sep.mp hpS
            exact hvle p hpB ⟨z, hzp, (hpair_ret_iff z p hzp rσ).mpr hzEq.symm⟩
        exact ⟨ZFSet.pair_mem_prod.mpr ⟨ZFSet.right_mem_sUnion_sUnion hpair, hlub.1⟩,
          σ, p₀, rσ, bSup bSet leB bZero S, hp₀, hσp, hpair, hlubStep, rfl⟩
  exact ⟨fun τ hτ ↦ hrecEq τ hτ ▸ hwfMem τ hτ,
    hwfDef.congr fun xs ↦ by rw [hrecEq _ (xs 0).2]⟩

private lemma sep_retractName_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne)
    {τ σ : ZFSet.{u}} (hτM : τ ∈ M) (hσM : σ ∈ M) :
    (bPoset bSet bZero).sep (fun p ↦ ∃ z : ZFSet.{u}, ZFSet.pair z p ∈ τ ∧
      retractName bSet leB bZero z = retractName bSet leB bZero σ) ∈ M := by
  let htr := hM.isTransitiveClass
  have hbpM := (hB.bPoset_mem hM).1
  obtain ⟨hretMem, hretDef⟩ := IsZFModel.retractName_mem_and_def hM hB
  have hrσM : retractName bSet leB bZero σ ∈ M := hretMem σ hσM
  have hdZp : IsDef M 2 fun xs ↦ ZFSet.pair (xs 0).1 (xs 1).1 ∈ τ :=
    ((zfDef_pairMem.toIsDef hM).relabel ![1, 2, 0]).fix ⟨τ, hτM⟩
  have hdRet : IsDef M 1 fun xs ↦
      retractName bSet leB bZero (xs 0).1 = retractName bSet leB bZero σ :=
    ((hretDef.relabel ![1, 0]).fix ⟨retractName bSet leB bZero σ, hrσM⟩).congr fun _ ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]
  exact ((IsDef.ex (hdZp.and (hdRet.relabel ![0]))).congr fun _ ↦
    ⟨fun ⟨z, hzp, heq⟩ ↦ ⟨⟨z, pair_left_mem_of_isTransitive htr
        (htr.mem_of_mem hτM hzp)⟩, hzp, heq⟩,
     fun ⟨z, hzp, heq⟩ ↦ ⟨z.1, hzp, heq⟩⟩).sep_mem htr hM.satisfiesComprehension hbpM

/-- For any `τ ∈ M` and nontrivial `M`-CBA `(bSet, leB, bZero, bOne)`,
`retractName bSet leB bZero τ` is a functional `(bSet \ {bZero})`-name (`Lemma retractdef`,
L447–469). -/
theorem retractName_isFunctionalName {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne) :
    ∀ τ ∈ M, IsFunctionalName (bPoset bSet bZero) (retractName bSet leB bZero τ) := by
  let htr := hM.isTransitiveClass
  intro τ
  induction τ using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
  | h τ ih =>
    intro hτM
    rw [isFunctionalName_iff]
    refine ⟨⟨fun y hy ↦ ?_, fun a b₁ b₂ h1 h2 ↦ ?_⟩, fun y hy ↦ ?_⟩
    · obtain ⟨σ, _, _, _, rfl⟩ := mem_retractName_iff.mp hy
      exact ⟨retractName bSet leB bZero σ, _, rfl⟩
    · obtain ⟨σ₁, _, _, _, heq1⟩ := mem_retractName_iff.mp h1
      obtain ⟨σ₂, _, _, _, heq2⟩ := mem_retractName_iff.mp h2
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective heq1
      obtain ⟨hσeq, rfl⟩ := ZFSet.pair_injective heq2
      have hS_eq :
          (bPoset bSet bZero).sep (fun p ↦ ∃ z : ZFSet.{u}, ZFSet.pair z p ∈ τ ∧
            retractName bSet leB bZero z = retractName bSet leB bZero σ₁) =
          (bPoset bSet bZero).sep (fun p ↦ ∃ z : ZFSet.{u}, ZFSet.pair z p ∈ τ ∧
            retractName bSet leB bZero z = retractName bSet leB bZero σ₂) := by
        simp only [hσeq]
      rw [hS_eq]
    · obtain ⟨σ, p₀, hp₀, hσp, rfl⟩ := mem_retractName_iff.mp hy
      have hσM : σ ∈ M := pair_left_mem_of_isTransitive htr (htr.mem_of_mem hτM hσp)
      let S := (bPoset bSet bZero).sep fun p ↦ ∃ z : ZFSet.{u}, ZFSet.pair z p ∈ τ ∧
        retractName bSet leB bZero z = retractName bSet leB bZero σ
      have hSM : S ∈ M := sep_retractName_mem hM hB hτM hσM
      have hSsub : S ⊆ bSet := ZFSet.sep_subset.trans ZFSet.sep_subset
      have hsMem : bSup bSet leB bZero S ∈ bSet := bSup_mem hB hSM hSsub
      have hp₀S : p₀ ∈ S := ZFSet.mem_sep.mpr ⟨hp₀, σ, hσp, rfl⟩
      have hsNe : bSup bSet leB bZero S ≠ bZero := by
        intro hbot
        have hp₀le : ZFSet.pair p₀ bZero ∈ leB := hbot ▸ le_bSup hB hSM hSsub hp₀S
        have hp₀B := (mem_bPoset_iff.mp hp₀).1
        exact (mem_bPoset_iff.mp hp₀).2
          (hB.2.2.2.2.2.1 p₀ hp₀B bZero hB.2.2.1 hp₀le (hB.2.2.2.2.2.2.1 p₀ hp₀B))
      exact ⟨retractName bSet leB bZero σ, bSup bSet leB bZero S, rfl,
        mem_bPoset_iff.mpr ⟨hsMem, hsNe⟩, ih σ (ZFSet.rank_lt_of_pair_mem hσp) hσM⟩

/-- Retraction property `r ∘ s = id` (`Lemma retractdef`, L461–468): on every functional
`(bSet \ {bZero})`-name `τ`, `retractName bSet leB bZero τ = τ`. -/
theorem retractName_eq_self_of_isFunctionalName {M : ZFClass.{u}}
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne) :
    ∀ {τ : ZFSet.{u}}, IsFunctionalName (bPoset bSet bZero) τ →
      retractName bSet leB bZero τ = τ := by
  intro τ
  induction τ using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
  | h τ ih =>
    intro hτ
    have hτ' := isFunctionalName_iff.mp hτ
    ext y
    rw [mem_retractName_iff]
    constructor
    · rintro ⟨σ, p₀, _, hσp, rfl⟩
      obtain ⟨_, _, heq, hp₀', hσfn⟩ := hτ'.2 (ZFSet.pair σ p₀) hσp
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective heq
      have hS_eq : ((bPoset bSet bZero).sep fun p ↦ ∃ z : ZFSet.{u}, ZFSet.pair z p ∈ τ ∧
          retractName bSet leB bZero z = retractName bSet leB bZero σ) = {p₀} := by
        ext p; simp only [ZFSet.mem_sep, ZFSet.mem_singleton]
        constructor
        · rintro ⟨_, z, hzp, hzEq⟩
          obtain ⟨_, _, heq', _, hzfn⟩ := hτ'.2 (ZFSet.pair z p) hzp
          obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective heq'
          rw [ih z (ZFSet.rank_lt_of_pair_mem hzp) hzfn,
            ih σ (ZFSet.rank_lt_of_pair_mem hσp) hσfn] at hzEq
          subst hzEq
          exact hτ'.1.2 z p p₀ hzp hσp
        · rintro rfl
          exact ⟨hp₀', σ, hσp, rfl⟩
      rw [hS_eq, hB.bSup_singleton (mem_bPoset_iff.mp hp₀').1,
        ih σ (ZFSet.rank_lt_of_pair_mem hσp) hσfn]
      exact hσp
    · intro hy
      obtain ⟨σ, p₀, rfl, hp₀, hσfn⟩ := hτ'.2 y hy
      have hS_eq : ((bPoset bSet bZero).sep fun p ↦ ∃ z : ZFSet.{u}, ZFSet.pair z p ∈ τ ∧
          retractName bSet leB bZero z = retractName bSet leB bZero σ) = {p₀} := by
        ext p; simp only [ZFSet.mem_sep, ZFSet.mem_singleton]
        constructor
        · rintro ⟨_, z, hzp, hzEq⟩
          obtain ⟨_, _, heq', _, hzfn⟩ := hτ'.2 (ZFSet.pair z p) hzp
          obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective heq'
          rw [ih z (ZFSet.rank_lt_of_pair_mem hzp) hzfn,
            ih σ (ZFSet.rank_lt_of_pair_mem hy) hσfn] at hzEq
          subst hzEq
          exact hτ'.1.2 z p p₀ hzp hy
        · rintro rfl
          exact ⟨hp₀, σ, hy, rfl⟩
      refine ⟨σ, p₀, hp₀, hy, ?_⟩
      rw [hS_eq, hB.bSup_singleton (mem_bPoset_iff.mp hp₀).1,
        ih σ (ZFSet.rank_lt_of_pair_mem hy) hσfn]

/-- **Lemma (L471–477)**: for any `(bSet \ {bZero})`-name `τ ∈ M`, the top element `bOne` forces
`τ = retractName bSet leB bZero τ`. -/
theorem forcesEq_one_retractName {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne)
    (hne : bZero ≠ bOne) :
    ∀ τ : ZFSet.{u}, τ ∈ M → IsPName (bPoset bSet bZero) τ →
      ZFSet.ForcesEq (bPoset bSet bZero) (bPosLe bSet leB bZero) bOne τ
        (retractName bSet leB bZero τ) := by
  let htr := hM.isTransitiveClass
  have hP := hB.isZFForcingPoset_bPoset hne
  intro τ
  induction τ using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
  | h τ ih =>
    intro hτM hτP
    have hτ' := isPName_iff.mp hτP
    refine ZFSet.forcesEq_iff.mpr ⟨hP.1, fun σ s hσ q hq _ hqs ↦ ?_,
        fun σ' s' hσ' q hq _ hqs' ↦ ?_⟩
    · obtain ⟨_, _, heq, hsB, hσP⟩ := hτ' (ZFSet.pair σ s) hσ
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective heq
      have hσM : σ ∈ M := pair_left_mem_of_isTransitive htr (htr.mem_of_mem hτM hσ)
      let S := (bPoset bSet bZero).sep fun p ↦ ∃ z : ZFSet.{u}, ZFSet.pair z p ∈ τ ∧
        retractName bSet leB bZero z = retractName bSet leB bZero σ
      have hSM : S ∈ M := sep_retractName_mem hM hB hτM hσM
      have hSsub : S ⊆ bSet := ZFSet.sep_subset.trans ZFSet.sep_subset
      have hsNe : bSup bSet leB bZero S ≠ bZero := by
        intro hbot
        have hsle : ZFSet.pair s bZero ∈ leB :=
          hbot ▸ le_bSup hB hSM hSsub (ZFSet.mem_sep.mpr ⟨hsB, σ, hσ, rfl⟩)
        exact (mem_bPoset_iff.mp hsB).2
          (hB.2.2.2.2.2.1 s (mem_bPoset_iff.mp hsB).1 bZero hB.2.2.1 hsle
            (hB.2.2.2.2.2.2.1 s (mem_bPoset_iff.mp hsB).1))
      have hs_mem : bSup bSet leB bZero S ∈ bPoset bSet bZero :=
        mem_bPoset_iff.mpr ⟨bSup_mem hB hSM hSsub, hsNe⟩
      have hqs' : ZFSet.pair q (bSup bSet leB bZero S) ∈ bPosLe bSet leB bZero :=
        pair_mem_bPosLe_iff.mpr ⟨hB.2.2.2.2.1.2.2.2.1 q (mem_bPoset_iff.mp hq).1 s
          (mem_bPoset_iff.mp hsB).1 _ (bSup_mem hB hSM hSsub)
          (pair_mem_bPosLe_iff.mp hqs).1
          (le_bSup hB hSM hSsub (ZFSet.mem_sep.mpr ⟨hsB, σ, hσ, rfl⟩)), hq, hs_mem⟩
      have hEq := ih σ (ZFSet.rank_lt_of_pair_mem hσ) hσM hσP
      exact ⟨q, hq, hP.2.2.1 q hq, retractName bSet leB bZero σ,
        bSup bSet leB bZero S,
        mem_retractName_iff.mpr ⟨σ, s, hsB, hσ, rfl⟩,
        hqs', hEq.mono hP hq (hP.2.2.2.2 q hq)⟩
    · obtain ⟨σ, p₀, hp₀, hσp, heq⟩ := mem_retractName_iff.mp hσ'
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective heq
      have hσM : σ ∈ M := pair_left_mem_of_isTransitive htr (htr.mem_of_mem hτM hσp)
      let S := (bPoset bSet bZero).sep fun p ↦ ∃ z : ZFSet.{u}, ZFSet.pair z p ∈ τ ∧
        retractName bSet leB bZero z = retractName bSet leB bZero σ
      have hSM : S ∈ M := sep_retractName_mem hM hB hτM hσM
      have hSsub : S ⊆ bSet := ZFSet.sep_subset.trans ZFSet.sep_subset
      obtain ⟨haSM, hmul⟩ := bMul_bSup_eq hB hM (mem_bPoset_iff.mp hq).1 hSM hSsub
      have hq_le_mul : bMul bSet leB bOne q (bSup bSet leB bZero S) = q :=
        hB.2.2.2.2.2.1 _ (bMul_mem hB hM (mem_bPoset_iff.mp hq).1 (bSup_mem hB hSM hSsub))
          _ (mem_bPoset_iff.mp hq).1
          (bMul_le_left hB hM (mem_bPoset_iff.mp hq).1 (bSup_mem hB hSM hSsub))
          (le_bMul hB hM (mem_bPoset_iff.mp hq).1 (bSup_mem hB hSM hSsub)
            (mem_bPoset_iff.mp hq).1
            (hB.2.2.2.2.1.2.2.1 q (mem_bPoset_iff.mp hq).1)
            (pair_mem_bPosLe_iff.mp hqs').1)
      have hex : ∃ p ∈ S, bMul bSet leB bOne q p ≠ bZero := by
        by_contra! hall
        have haSsub : bSet.sep (fun z ↦ ∃ s ∈ S, z = bMul bSet leB bOne q s) ⊆ {bZero} := by
          intro z hz
          obtain ⟨_, p, hpS, rfl⟩ := ZFSet.mem_sep.mp hz
          exact ZFSet.mem_singleton.mpr (hall p hpS)
        have hle_zero : ZFSet.pair q bZero ∈ leB := by
          rw [← hq_le_mul, hmul]
          exact bSup_le hB haSM ZFSet.sep_subset hB.2.2.1 fun z hz ↦ by
            rw [ZFSet.mem_singleton.mp (haSsub hz)]
            exact hB.2.2.2.2.1.2.2.1 bZero hB.2.2.1
        exact (mem_bPoset_iff.mp hq).2
          (hB.2.2.2.2.2.1 q (mem_bPoset_iff.mp hq).1 bZero hB.2.2.1 hle_zero
            (hB.2.2.2.2.2.2.1 q (mem_bPoset_iff.mp hq).1))
      obtain ⟨p, hpS, hqp_ne⟩ := hex
      obtain ⟨hpB, z, hzp, hzEq⟩ := ZFSet.mem_sep.mp hpS
      obtain ⟨_, _, heq'', _, hzP⟩ := hτ' (ZFSet.pair z p) hzp
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective heq''
      have hqp_mem : bMul bSet leB bOne q p ∈ bPoset bSet bZero :=
        mem_bPoset_iff.mpr ⟨bMul_mem hB hM (mem_bPoset_iff.mp hq).1 (mem_bPoset_iff.mp hpB).1,
          hqp_ne⟩
      have hrq : ZFSet.pair (bMul bSet leB bOne q p) q ∈ bPosLe bSet leB bZero :=
        pair_mem_bPosLe_iff.mpr ⟨bMul_le_left hB hM (mem_bPoset_iff.mp hq).1
          (mem_bPoset_iff.mp hpB).1, hqp_mem, hq⟩
      have hrp : ZFSet.pair (bMul bSet leB bOne q p) p ∈ bPosLe bSet leB bZero :=
        pair_mem_bPosLe_iff.mpr ⟨bMul_le_right hB hM (mem_bPoset_iff.mp hq).1
          (mem_bPoset_iff.mp hpB).1, hqp_mem, hpB⟩
      have hzM : z ∈ M := pair_left_mem_of_isTransitive htr (htr.mem_of_mem hτM hzp)
      have hEq1 : ZFSet.ForcesEq (bPoset bSet bZero) (bPosLe bSet leB bZero)
          (bMul bSet leB bOne q p) z (retractName bSet leB bZero z) :=
        (ih z (ZFSet.rank_lt_of_pair_mem hzp) hzM hzP).mono hP hqp_mem (hP.2.2.2.2 _ hqp_mem)
      rw [hzEq] at hEq1
      exact ⟨bMul bSet leB bOne q p, hqp_mem, hrq, z, p, hzp, hrp, hEq1⟩

/-- **Lemma `retractionpreservesforcing`** (`main.tex` L481–490): the retraction
`r : M^{B \ {0}} → M^B_fun` preserves and reflects forcing of every formula `φ` below every
nonzero condition `p ∈ B \ {0}`. -/
theorem retractionPreservesForcing {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne)
    (hne : bZero ≠ bOne) {n : ℕ} (φ : SetFormula n) (τ : Fin n → M)
    (hτ : ∀ k : Fin n, IsPName (bPoset bSet bZero) (τ k).1)
    {p : ZFSet.{u}} (hp : p ∈ bPoset bSet bZero) :
    PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) p φ τ ↔
      PNameForces M (bPoset bSet bZero) (bPosLe bSet leB bZero) p φ
        (fun k ↦ ⟨retractName bSet leB bZero (τ k).1,
          (IsZFModel.retractName_mem_and_def hM hB).1 _ (τ k).2⟩) := by
  obtain ⟨hbpM, _⟩ := hB.bPoset_mem hM
  have hP := hB.isZFForcingPoset_bPoset hne
  rw [pNameForces_iff_forces hM hP hbpM, pNameForces_iff_forces hM hP hbpM]
  have heq1 : ∀ k : Fin n,
      ZFSet.ForcesEq (bPoset bSet bZero) (bPosLe bSet leB bZero) p (τ k).1
        (retractName bSet leB bZero (τ k).1) := fun k ↦
    (forcesEq_one_retractName hM hB hne (τ k).1 (τ k).2 (hτ k)).mono hP hp (hP.2.2.2.2 p hp)
  exact ⟨Forces.congr_eq hP φ.toBoundedFormula heq1,
    Forces.congr_eq hP φ.toBoundedFormula fun k ↦ ZFSet.forcesEq_symm (heq1 k)⟩


/-! ### 3. Internal $V^{\mathbb{B}}$ Stages and Repaired `Prop VBandfuncionalnames` -/


/-- Helper cumulative hierarchy on ordinal-coded sets `s : ZFSet.{u}`. -/
noncomputable def vbStageSet (M : ZFClass.{u}) (bSet : ZFSet.{u}) : ZFSet.{u} → ZFSet.{u} :=
  WellFounded.fix (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))) fun s ih ↦
    ZFSet.iUnion fun t : s ↦
      ((ZFClass.powersetM M ((ih t.1 (ZFSet.rank_lt_of_mem t.2)).prod bSet)).sep IsZFPartialFunc)

/-- Cumulative hierarchy `V_α^B` inside `M` (`Def BooleanvalueinV^B`, L258–268): functions in `M`
with domain in `⋃_{β < α} V_β^B` and values in `bSet`. -/
noncomputable def vbStage (M : ZFClass.{u}) (bSet : ZFSet.{u}) (α : Ordinal.{u}) : ZFSet.{u} :=
  vbStageSet M bSet α.toZFSet

/-- Positive-valued cumulative hierarchy `V_α^{B \ {0}}` inside `M` (requiring `im(f) ⊆ B \ {0}`),
giving the exact repaired isomorphism `V^{B \ {0}} = M^B_fun`. -/
noncomputable def vbZeroFreeStage (M : ZFClass.{u}) (bSet bZero : ZFSet.{u}) :
    Ordinal.{u} → ZFSet.{u} :=
  vbStage M (bPoset bSet bZero)

@[simp]
theorem vbStage_zero (M : ZFClass.{u}) (bSet : ZFSet.{u}) :
    vbStage M bSet 0 = ∅ := by
  rw [vbStage, vbStageSet, WellFounded.fix_eq]
  ext x
  simp only [mem_iUnion, notMem_empty, iff_false]
  rintro ⟨⟨t, ht⟩, _⟩
  obtain ⟨β, hβ, _⟩ := Ordinal.mem_toZFSet_iff.mp ht
  exact (not_lt_of_ge (bot_le : (0 : Ordinal.{u}) ≤ β) hβ).elim

theorem mem_vbStage_iff_lt {M : ZFClass.{u}} {bSet x : ZFSet.{u}} {α : Ordinal.{u}} :
    x ∈ vbStage M bSet α ↔
      ∃ β < α, x ∈ (ZFClass.powersetM M ((vbStage M bSet β).prod bSet)).sep IsZFPartialFunc := by
  conv_lhs => rw [vbStage, vbStageSet, WellFounded.fix_eq]
  simp only [mem_iUnion]
  constructor
  · rintro ⟨⟨t, ht⟩, hmem⟩
    obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ht
    exact ⟨β, hβ, hmem⟩
  · rintro ⟨β, hβ, hmem⟩
    exact ⟨⟨β.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ⟩, hmem⟩

theorem vbStage_mono {M : ZFClass.{u}} {bSet : ZFSet.{u}} {α₁ α₂ : Ordinal.{u}}
    (hle : α₁ ≤ α₂) : vbStage M bSet α₁ ⊆ vbStage M bSet α₂ := by
  intro x hx
  obtain ⟨β, hβ, hmem⟩ := mem_vbStage_iff_lt.mp hx
  exact mem_vbStage_iff_lt.mpr ⟨β, lt_of_lt_of_le hβ hle, hmem⟩

@[simp]
theorem vbStage_succ (M : ZFClass.{u}) (bSet : ZFSet.{u}) (α : Ordinal.{u}) :
    vbStage M bSet (α + 1) =
      (ZFClass.powersetM M ((vbStage M bSet α).prod bSet)).sep IsZFPartialFunc := by
  ext x
  rw [mem_vbStage_iff_lt]
  constructor
  · rintro ⟨β, hβ, hmem⟩
    rw [Order.lt_add_one_iff] at hβ
    obtain ⟨hxpow, hpf⟩ := mem_sep.mp hmem
    obtain ⟨hxsub, hxM⟩ := ZFClass.mem_powersetM_iff.mp hxpow
    refine mem_sep.mpr ⟨ZFClass.mem_powersetM_iff.mpr ⟨fun z hz ↦ ?_, hxM⟩, hpf⟩
    obtain ⟨a, b, rfl⟩ := hpf.1 z hz
    obtain ⟨hz1, hz2⟩ := pair_mem_prod.mp (hxsub hz)
    exact pair_mem_prod.mpr ⟨vbStage_mono hβ hz1, hz2⟩
  · intro hmem
    exact ⟨α, Order.lt_add_one_iff.mpr le_rfl, hmem⟩



/-- Membership in `⋃_{α} vbStage M bSet α` characterizes functional `bSet`-names inside `M`. -/
theorem exists_mem_vbStage_iff {M : ZFClass.{u}} (hM : M.IsZFModel) {bSet x : ZFSet.{u}} :
    (∃ α : Ordinal.{u}, x ∈ vbStage M bSet α) ↔
      x ∈ M ∧ IsFunctionalName bSet x := by
  constructor
  · rintro ⟨α, hx⟩
    induction α using (wellFounded_lt (α := Ordinal.{u})).induction generalizing x with
    | h α ih =>
      obtain ⟨β, hβ, hxsep⟩ := mem_vbStage_iff_lt.mp hx
      obtain ⟨hxpow, hxpf⟩ := ZFSet.mem_sep.mp hxsep
      obtain ⟨hxsub, hxM⟩ := mem_powersetM_iff.mp hxpow
      refine ⟨hxM, isFunctionalName_iff.mpr ⟨hxpf, fun z hz ↦ ?_⟩⟩
      obtain ⟨σ, p, rfl⟩ := hxpf.1 z hz
      obtain ⟨hσ, hp⟩ := ZFSet.pair_mem_prod.mp (hxsub hz)
      exact ⟨σ, p, rfl, hp, (ih β hβ hσ).2⟩
  · rintro ⟨hxM, hfn⟩
    refine ⟨x.rank + 1, ?_⟩
    induction x using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
    | h x ih =>
      rw [vbStage_succ, ZFSet.mem_sep, mem_powersetM_iff]
      have hfn' := isFunctionalName_iff.mp hfn
      refine ⟨⟨fun z hz ↦ ?_, hxM⟩, hfn'.1⟩
      obtain ⟨σ, p, rfl, hp, hσfn⟩ := hfn'.2 z hz
      have hσM : σ ∈ M := pair_left_mem_of_isTransitive hM.isTransitiveClass
        (hM.isTransitiveClass.mem_of_mem hxM hz)
      have hσlt : σ.rank < x.rank := ZFSet.rank_lt_of_pair_mem hz
      have hσst := ih σ hσlt hσM hσfn
      exact ZFSet.pair_mem_prod.mpr ⟨vbStage_mono (Order.add_one_le_iff.mpr hσlt) hσst, hp⟩

/-- **Repaired `Prop \ref{VBandfuncionalnames}`**: restricting $V^B$ (`L264`) to positive-valued
functions (`vbZeroFreeStage`, `im(f) ⊆ B \ {0}`) recovers exact equality with `M^B_fun` inside `M`.
-/
theorem vbZeroFree_iff_isFunctionalName {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet bZero x : ZFSet.{u}} :
    (∃ α : Ordinal.{u}, x ∈ vbZeroFreeStage M bSet bZero α) ↔
      x ∈ M ∧ IsFunctionalName (bPoset bSet bZero) x :=
  exists_mem_vbStage_iff hM

/-- **Erratum witness for `Prop \ref{VBandfuncionalnames}` (L493–533)**: on the 2-element
regular-open complete Boolean algebra `roSet Set.univ {∅} {pair ∅ ∅}` (`bZero = ∅`, `bOne = {∅}`),
`u = {(∅, ∅)}` has `im(u) = {∅} ⊆ B` and belongs to `V_2^B`, so `u ∈ V^B`, yet `0 ∈ im(u)`
excludes `u` from `M^B_fun`, and `retractName` collapses both `∅` and `u` to `∅`. -/
theorem vb_strictly_contains_fun_bool :
    let pSet : ZFSet.{u} := {∅}
    let leSet : ZFSet.{u} := {ZFSet.pair ∅ ∅}
    let bSet := roSet (Set.univ : ZFClass.{u}) pSet leSet
    let leB := roLe (Set.univ : ZFClass.{u}) pSet leSet
    let u : ZFSet.{u} := {ZFSet.pair ∅ ∅}
    IsModelCBA (Set.univ : ZFClass.{u}) bSet leB ∅ {∅} ∧
    (∅ : ZFSet.{u}) ≠ {∅} ∧
    u ∈ vbStage (Set.univ : ZFClass.{u}) bSet 2 ∧
    ¬ IsFunctionalName (bPoset bSet ∅) u ∧
    retractName bSet leB ∅ u = ∅ := by
  intro pSet leSet bSet leB u
  have hP : ZFSet.IsZFForcingPoset pSet leSet ∅ := by
    refine ⟨ZFSet.mem_singleton.mpr rfl, fun z hz ↦ ?_, fun p hp ↦ ?_,
      fun p hp q hq r hr hpq _ ↦ ?_, fun p hp ↦ ?_⟩
    · rw [ZFSet.mem_singleton.mp hz]
      exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl, ZFSet.mem_singleton.mpr rfl⟩
    · rw [ZFSet.mem_singleton.mp hp]; exact ZFSet.mem_singleton.mpr rfl
    · rw [ZFSet.mem_singleton.mp hp, ZFSet.mem_singleton.mp hr]; exact ZFSet.mem_singleton.mpr rfl
    · rw [ZFSet.mem_singleton.mp hp]; exact ZFSet.mem_singleton.mpr rfl
  have hB := isModelCBA_roSet isZFCModel_univ.isZFModel hP trivial trivial
  have hne : (∅ : ZFSet.{u}) ≠ {∅} := by
    intro h
    have hmem : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
    rw [← h] at hmem
    exact ZFSet.notMem_empty _ hmem
  have h0_st1 : (∅ : ZFSet.{u}) ∈ vbStage (Set.univ : ZFClass.{u}) bSet 1 := by
    rw [show (1 : Ordinal.{u}) = 0 + 1 from (zero_add 1).symm,
      vbStage_succ, ZFSet.mem_sep, mem_powersetM_iff]
    exact ⟨⟨fun _ hz ↦ (ZFSet.notMem_empty _ hz).elim, trivial⟩,
      ⟨fun _ hz ↦ (ZFSet.notMem_empty _ hz).elim, fun _ _ _ h1 ↦ (ZFSet.notMem_empty _ h1).elim⟩⟩
  have hu_st2 : u ∈ vbStage (Set.univ : ZFClass.{u}) bSet 2 := by
    rw [show (2 : Ordinal.{u}) = 1 + 1 from one_add_one_eq_two.symm,
      vbStage_succ, ZFSet.mem_sep, mem_powersetM_iff]
    refine ⟨⟨fun z hz ↦ ?_, trivial⟩, ⟨fun z hz ↦ ⟨∅, ∅, ZFSet.mem_singleton.mp hz⟩,
      fun a b₁ b₂ h1 h2 ↦ ?_⟩⟩
    · rw [ZFSet.mem_singleton.mp hz]
      exact ZFSet.pair_mem_prod.mpr ⟨h0_st1, hB.2.2.1⟩
    · exact (ZFSet.pair_injective (ZFSet.mem_singleton.mp h1)).2.trans
        (ZFSet.pair_injective (ZFSet.mem_singleton.mp h2)).2.symm
  have hu_not_fun : ¬ IsFunctionalName (bPoset bSet ∅) u := by
    intro hfun
    obtain ⟨σ, p, heq, hp, _⟩ :=
      (isFunctionalName_iff.mp hfun).2 (ZFSet.pair ∅ ∅) (ZFSet.mem_singleton.mpr rfl)
    obtain ⟨_, rfl⟩ := ZFSet.pair_injective heq
    exact (mem_bPoset_iff.mp hp).2 rfl
  have hu_ret : retractName bSet leB ∅ u = ∅ := by
    ext y
    rw [mem_retractName_iff]
    refine ⟨fun ⟨σ, p₀, hp₀, hmem, _⟩ ↦ ?_, fun hy ↦ (ZFSet.notMem_empty _ hy).elim⟩
    obtain ⟨_, rfl⟩ := ZFSet.pair_injective (ZFSet.mem_singleton.mp hmem)
    exact ((mem_bPoset_iff.mp hp₀).2 rfl).elim
  exact ⟨hB, hne, hu_st2, hu_not_fun, hu_ret⟩


end Papers.arxiv_2605_26896

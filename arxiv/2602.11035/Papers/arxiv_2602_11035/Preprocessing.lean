module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julie Cailler, Noé Delorme, Simon Perdrix,
   Sophie Tourret, "Towards Term-based Verification of Diagrammatic Equivalence",
   arXiv:2602.11035, https://arxiv.org/abs/2602.11035. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11035.NormalForm

/-!
# Preprocessed Terms `⟨Σ⟩^pp` and Example 1 (Section 3.1)

This module formalizes the preprocessed term fragment `⟨Σ⟩^pp` (`main.tex:393`) and Example 1
(`main.tex:343-348`) of *Towards Term-based Verification of Diagrammatic Equivalence*
(`arXiv:2602.11035`).

## Main definitions

* `RawTerm.Shielded`, `Term.IsPreprocessed`, and `PreprocessedTerm`: the parallel-shielding
  invariant characterizing `⟨Σ⟩^pp`.
* `preprocess`: the preprocessing map replacing each generator `g` by `L^0_0(g)`.
* `Example1Gen`, `example1Sig`: the two-generator signature `{A : 1 → 1, B : 2 → 2}` of Example 1.

## Main results

* `preprocess_isPreprocessed` and `freeProEq_preprocess`: every term preprocesses into an
  equivalent term in `⟨Σ⟩^pp`.
* `Term.IsNormalForm.isPreprocessed` and `exists_isPreprocessed_not_isNormalForm`:
  `⟨Σ⟩^nf ⊂ ⟨Σ⟩^pp`.
* `not_in_preprocess_image_of_nf`: `L^1_0(g) ∈ ⟨Σ⟩^nf` lies outside the literal range of
  `preprocess`.
* `example1_nf`: verification of Example 1 (`main.tex:343-348`).
-/

public section

namespace Papers.arxiv_2602_11035

universe u

/-! ### Preprocessing `⟨Σ⟩^pp` (`main.tex:393`) -/

/-- Parallel-shielding invariant characterizing preprocessed terms: `Shielded L R t` holds when
every generator in `t` sits inside both a left `⊗` (provided by context if `L = true`) and a
right `⊗` (provided by context if `R = true`). -/
@[expose]
def RawTerm.Shielded {Gen : Type u} (L R : Bool) : RawTerm Gen → Prop
  | .id _ => True
  | .gen _ => L = true ∧ R = true
  | .seq u v => Shielded L R u ∧ Shielded L R v
  | .par u v => Shielded L true u ∧ Shielded true R v

/-- Monotonicity of `RawTerm.Shielded` in the left/right shielding flags. -/
theorem RawTerm.Shielded.mono {Gen : Type u} {L L' R R' : Bool} {t : RawTerm Gen}
    (hL : L = true → L' = true) (hR : R = true → R' = true)
    (ht : t.Shielded L R) : t.Shielded L' R' := by
  induction t generalizing L L' R R' with
  | id _ => trivial
  | gen _ => exact ⟨hL ht.1, hR ht.2⟩
  | seq u v ihu ihv => exact ⟨ihu hL hR ht.1, ihv hL hR ht.2⟩
  | par u v ihu ihv =>
    exact ⟨ihu hL (fun _ ↦ rfl) ht.1, ihv (fun _ ↦ rfl) hR ht.2⟩

/-- A term `t ∈ ⟨Σ⟩` belongs to the preprocessed fragment `⟨Σ⟩^pp` (`main.tex:393`) if every
generator occurrence is shielded on both sides by parallel compositions. -/
def Term.IsPreprocessed {S : Signature.{u}} (t : Term S) : Prop :=
  t.raw.Shielded false false

/-- Characterization of `Term.IsPreprocessed` via `RawTerm.Shielded`. -/
theorem Term.isPreprocessed_iff {S : Signature.{u}} (t : Term S) :
    t.IsPreprocessed ↔ t.raw.Shielded false false := by rfl

/-- The subtype of preprocessed terms `⟨Σ⟩^pp` (`main.tex:393`). -/
@[ext]
structure PreprocessedTerm (S : Signature.{u}) where
  /-- Underlying well-formed term. -/
  toTerm : Term S
  /-- Proof that the term is preprocessed (`∈ ⟨Σ⟩^pp`). -/
  preprocessed : toTerm.IsPreprocessed

/-- Raw preprocessing map replacing every generator `g` with `L^0_0(g) = id_0 ⊗ (g ⊗ id_0)`
(`main.tex:393`). -/
@[expose]
def RawTerm.preprocess {Gen : Type u} : RawTerm Gen → RawTerm Gen
  | .id n => .id n
  | .gen g => layerRaw 0 0 g
  | .seq u v => .seq u.preprocess v.preprocess
  | .par u v => .par u.preprocess v.preprocess

@[simp] theorem RawTerm.preprocess_dom {S : Signature.{u}} (t : RawTerm S.Gen) :
    t.preprocess.dom S = t.dom S := by
  induction t with
  | id _ => rfl
  | gen g => simp [preprocess]
  | seq u _ ihu _ => simpa [preprocess] using ihu
  | par u v ihu ihv => simp [preprocess, ihu, ihv]

@[simp] theorem RawTerm.preprocess_cod {S : Signature.{u}} (t : RawTerm S.Gen) :
    t.preprocess.cod S = t.cod S := by
  induction t with
  | id _ => rfl
  | gen g => simp [preprocess]
  | seq _ v _ ihv => simpa [preprocess] using ihv
  | par u v ihu ihv => simp [preprocess, ihu, ihv]

theorem RawTerm.preprocess_wf {S : Signature.{u}} {t : RawTerm S.Gen} (ht : t.WellFormed S) :
    t.preprocess.WellFormed S := by
  induction t with
  | id _ => trivial
  | gen _ => exact ⟨trivial, trivial, trivial⟩
  | seq u v ihu ihv =>
    rcases ht with ⟨hu, hv, huv⟩
    exact ⟨ihu hu, ihv hv, by simp [huv]⟩
  | par u v ihu ihv =>
    exact ⟨ihu ht.1, ihv ht.2⟩

theorem RawTerm.preprocess_shielded {Gen : Type u} (t : RawTerm Gen) :
    t.preprocess.Shielded false false := by
  induction t with
  | id _ => trivial
  | gen _ => exact ⟨trivial, ⟨rfl, rfl⟩, trivial⟩
  | seq u v ihu ihv => exact ⟨ihu, ihv⟩
  | par u v ihu ihv =>
    exact ⟨ihu.mono (fun h ↦ h) (fun _ ↦ rfl), ihv.mono (fun _ ↦ rfl) (fun h ↦ h)⟩

/-- Preprocessing map `⟨Σ⟩ → ⟨Σ⟩^pp` replacing each generator `g` by `L^0_0(g)`
(`main.tex:393`). -/
def preprocess {S : Signature.{u}} (t : Term S) : Term S :=
  ⟨t.raw.preprocess, RawTerm.preprocess_wf t.wf⟩

@[simp] theorem preprocess_raw {S : Signature.{u}} (t : Term S) :
    (preprocess t).raw = t.raw.preprocess := by rfl

@[simp] theorem preprocess_dom {S : Signature.{u}} (t : Term S) : (preprocess t).dom = t.dom :=
  RawTerm.preprocess_dom t.raw

@[simp] theorem preprocess_cod {S : Signature.{u}} (t : Term S) : (preprocess t).cod = t.cod :=
  RawTerm.preprocess_cod t.raw

@[simp] theorem preprocess_id {S : Signature.{u}} (n : ℕ) :
    preprocess (Term.id (S := S) n) = Term.id n := by
  ext; rfl

@[simp] theorem preprocess_gen {S : Signature.{u}} (g : S.Gen) :
    preprocess (Term.gen (S := S) g) = layerTerm 0 0 g := by
  ext; rfl

@[simp] theorem preprocess_seq {S : Signature.{u}} (u v : Term S) (h : u.cod = v.dom) :
    preprocess (Term.seq u v h) = Term.seq (preprocess u) (preprocess v) (by simp [h]) := by
  ext; rfl

@[simp] theorem preprocess_par {S : Signature.{u}} (u v : Term S) :
    preprocess (Term.par u v) = Term.par (preprocess u) (preprocess v) := by
  ext; rfl

/-- Every preprocessed term `preprocess t` belongs to `⟨Σ⟩^pp`. -/
theorem preprocess_isPreprocessed {S : Signature.{u}} (t : Term S) :
    (preprocess t).IsPreprocessed :=
  RawTerm.preprocess_shielded t.raw

/-- Preprocessing preserves equivalence in `PRO_Σ` (`main.tex:393`). -/
theorem freeProEq_preprocess {S : Signature.{u}} (t : Term S) :
    FreeProEq S (preprocess t) t := by
  rcases t with ⟨raw, wf⟩
  induction raw with
  | id n => exact ProEq.refl (Term.id n)
  | gen g =>
    exact ProEq.trans (ProEq.par_id_left (Term.par (Term.gen g) (Term.id 0)))
      (ProEq.par_id_right (Term.gen g))
  | seq u v ihu ihv =>
    rcases wf with ⟨hu, hv, huv⟩
    have hpre : (preprocess ⟨u, hu⟩).cod = (preprocess ⟨v, hv⟩).dom := by
      simp only [preprocess_cod, preprocess_dom]; exact huv
    have huv' : (Term.mk u hu).cod = (Term.mk v hv).dom := huv
    exact ProEq.seq_congr hpre huv' (ihu hu) (ihv hv)
  | par u v ihu ihv =>
    rcases wf with ⟨hu, hv⟩
    exact ProEq.par_congr (ihu hu) (ihv hv)

/-- Every term in normal form is preprocessed (`⟨Σ⟩^nf ⊂ ⟨Σ⟩^pp`, `main.tex:393`). -/
theorem Term.IsNormalForm.isPreprocessed {S : Signature.{u}} {t : Term S}
    (ht : t.IsNormalForm) : t.IsPreprocessed := by
  rcases t with ⟨raw, wf⟩
  change raw.Shielded false false
  have hraw : raw.IsNormalForm S := (Term.isNormalForm_iff _).mp ht
  clear wf ht
  cases hraw with
  | id _ => trivial
  | layers hnf =>
    induction hnf with
    | single k ℓ g => exact ⟨trivial, ⟨rfl, rfl⟩, trivial⟩
    | cons k ℓ g _ _ ih => exact ⟨⟨trivial, ⟨rfl, rfl⟩, trivial⟩, ih⟩

/-- Every layer `L^k_ℓ(g)` satisfies `Shielded L R` for all shielding flags `L, R`. -/
theorem RawTerm.shielded_layerRaw {Gen : Type u} (L R : Bool) (k ℓ : ℕ) (g : Gen) :
    (layerRaw k ℓ g).Shielded L R :=
  ⟨trivial, ⟨rfl, rfl⟩, trivial⟩

/-- The inclusion `⟨Σ⟩^nf ⊂ ⟨Σ⟩^pp` (`main.tex:393`) is strict for every signature `S`. -/
theorem exists_isPreprocessed_not_isNormalForm (S : Signature.{u}) :
    ∃ t : Term S, t.IsPreprocessed ∧ ¬ t.IsNormalForm := by
  refine ⟨Term.par (Term.id 0) (Term.id 0), ⟨trivial, trivial⟩, ?_⟩
  intro h
  have hraw : (RawTerm.par (.id 0) (.id 0)).IsNormalForm S := (Term.isNormalForm_iff _).mp h
  cases hraw with
  | layers hnf => cases hnf

private theorem rawPreprocess_ne_gen {Gen : Type u} (t : RawTerm Gen) (g : Gen) :
    t.preprocess ≠ .gen g := by
  cases t <;> simp [RawTerm.preprocess, layerRaw_eq]

/-- A normal-form layer `L^1_0(g)` lies in `⟨Σ⟩^nf` (and hence in `⟨Σ⟩^pp` under
`RawTerm.Shielded false false`), yet cannot lie in the literal image of `preprocess`
(`g ↦ L^0_0(g)`), witnessing why `⟨Σ⟩^pp` (`main.tex:393`) requires the parallel-shielding
invariant rather than `Set.range preprocess`. -/
theorem not_in_preprocess_image_of_nf {S : Signature.{u}} (g : S.Gen) :
    (layerTerm (S := S) 1 0 g).IsNormalForm ∧
      ∀ u : Term S, preprocess u ≠ layerTerm (S := S) 1 0 g := by
  refine ⟨Term.isNormalForm_layer 1 0 g, fun u hu ↦ ?_⟩
  have hraw : u.raw.preprocess = .par (.id 1) (.par (.gen g) (.id 0)) := by
    simpa [preprocess_raw, layerTerm_raw, layerRaw_eq] using congrArg Term.raw hu
  cases hu_raw : u.raw with
  | id n => simp [hu_raw, RawTerm.preprocess] at hraw
  | gen g' => simp [hu_raw, RawTerm.preprocess, layerRaw_eq] at hraw
  | seq a b => simp [hu_raw, RawTerm.preprocess] at hraw
  | par a b =>
    rw [hu_raw, RawTerm.preprocess] at hraw
    injection hraw with _ hb
    cases b with
    | id n => simp [RawTerm.preprocess] at hb
    | gen g' => simp [RawTerm.preprocess, layerRaw_eq] at hb
    | seq x y => simp [RawTerm.preprocess] at hb
    | par x y =>
      simp only [RawTerm.preprocess] at hb
      injection hb with hx _
      exact rawPreprocess_ne_gen x g hx

/-! ### Example 1 (`main.tex:343-348`) -/

/-- Two-generator signature `{A : 1 → 1, B : 2 → 2}` from Example 1 (`main.tex:343-348`). -/
inductive Example1Gen : Type
  | A : Example1Gen
  | B : Example1Gen
  deriving DecidableEq

/-- Signature `{A : 1 → 1, B : 2 → 2}` of Example 1 (`main.tex:343-348`). -/
@[expose]
def example1Sig : Signature.{0} where
  Gen := Example1Gen
  dom
    | .A => 1
    | .B => 2
  cod
    | .A => 1
    | .B => 2

/-- `example1Sig` is state-and-effect-free. -/
theorem example1Sig_stateEffectFree : example1Sig.StateEffectFree :=
  (Signature.stateEffectFree_iff example1Sig).mpr fun g ↦ by
    cases g <;> simp [example1Sig]

/-- Verification of Example 1 (`main.tex:343-348`): the term
`((A ; id_1) ⊗ ((A ⊗ A) ; B)) ; (B ⊗ A)` normalizes to
`L⃗^{[0,1,2,1,0,2]}_{[2,1,0,0,1,0]}([A, A, A, B, B, A])`, which is in normal form. -/
theorem example1_nf :
    let A : Term example1Sig := Term.gen (S := example1Sig) .A
    let B : Term example1Sig := Term.gen (S := example1Sig) .B
    let t : Term example1Sig :=
      Term.seq
        (Term.par (Term.seq A (Term.id 1) rfl)
          (Term.seq (Term.par A A) B rfl))
        (Term.par B A) rfl
    let targetLayers : List (Layer example1Sig) :=
      [⟨1, 1, Example1Gen.A⟩, ⟨2, 0, Example1Gen.A⟩, ⟨1, 0, Example1Gen.B⟩,
        ⟨0, 1, Example1Gen.B⟩, ⟨2, 0, Example1Gen.A⟩]
    (nf t).raw = layerListToRaw ⟨0, 2, Example1Gen.A⟩ targetLayers ∧ (nf t).IsNormalForm := by
  constructor
  · rw [nf_raw]; rfl
  · exact nf_isNormalForm example1Sig_stateEffectFree _

end Papers.arxiv_2602_11035

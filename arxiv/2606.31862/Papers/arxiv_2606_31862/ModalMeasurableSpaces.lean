module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Bezhanishvili, Jim de Groot, Lawrence
   S. Moss, "Modal Measurable Logics via a Modal Loomis-Sikorski Representation Theorem",
   arXiv:2606.31862, https://arxiv.org/abs/2606.31862, DOI: https://doi.org/10.4204/EPTCS.447.9.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31862.AlgebraicSemantics

/-!
# Modal Measurable Spaces, Pointwise Measurable Compactness, and Soundness

This module formalizes modal measurable spaces $\mathfrak{F} = (X, R, \Sigma)$, modal measurable
models $\mathfrak{M} = (\mathfrak{F}, V)$, truth sets $\llbracket \varphi \rrbracket^{\mathfrak{M}}$
and their measurability, the complex $\sigma$-modal algebra $\mathfrak{F}^+ = (\Sigma, \ddiamond)$,
pointwise measurable compactness, the non-compact counterexample on $\omega$, and soundness of
$\mathsf{K}_\sigma$ and $\mathsf{MLS}$.

## Main declarations

- `ModalMeasurableSpace`, `ModalMeasurableSpace.toMeasurableSpace`,
  `ModalMeasurableSpace.ofMeasurableSpace`: modal measurable spaces $\mathfrak{F} = (X, R, \Sigma)$.
- `ModalMeasurableSpace.ComplexAlgebra`: the complex $\sigma$-modal algebra
  $\mathfrak{F}^+ = (\Sigma, \ddiamond)$.
- `ModalMeasurableModel`, `truthSet`, `truthSet_mem`, `truthSet_eq_coe_eval`: modal measurable
  models and measurability of truth sets.
- `MMSValidOn`, `MMSSetValidOn`, `MMSValid`, `PMMSValid`,
  `mmsValidOn_iff_algValid_complexAlgebra`: semantic validity on modal measurable spaces and
  equivalence with validity in the complex algebra $\mathfrak{F}^+$.
- `IsMeasurablyCompact`, `IsPointwiseMeasurablyCompact`: measurably compact subsets and
  pointwise measurably compact modal measurable spaces.
- `nonempty_measurableSigmaModalAlgebra_iff_isPointwiseMeasurablyCompact`: characterization of
  when $\mathfrak{F}^+$ is a measurable $\sigma$-modal algebra.
- `natUniversalMMS`, `not_isPointwiseMeasurablyCompact_natUniversalMMS`: counterexample on
  $\omega$ with universal accessibility relation.
- `ksigma_sound_mms`, `mls_sound_pmms`: soundness of $\mathsf{K}_\sigma \oplus \mathrm{Ax}$ and
  $\mathsf{MLS} \oplus \mathrm{Ax}$ with respect to (pointwise measurably compact) modal
  measurable spaces.

## Source correspondence

- `aiml.tex` (Section 5):
  - Definition 5.1 (`def:mod-meas-space`, `aiml.tex:592-614`): `ModalMeasurableSpace`,
    `ModalMeasurableModel`, `truthSet`, `MMSValidOn`, `MMSValid`.
  - Lemma 5.2 (`aiml.tex:618-621`): `truthSet_mem`.
  - Definition 5.3 (`aiml.tex:625-628`): `ModalMeasurableSpace.ComplexAlgebra`.
  - Lemma 5.4 (`lem:sound-alg`, `aiml.tex:637-653`): `ModalSigmaField.instSigmaModalAlgebra`
    (from `PaperLib.Logic.SigmaModalAlgebra.Basic`) and
    `mmsValidOn_iff_algValid_complexAlgebra`.
  - Definition 5.5 (`aiml.tex:658-671`): `IsMeasurablyCompact`, `IsPointwiseMeasurablyCompact`.
  - Lemma 5.6 (`lem:ls`, `aiml.tex:673-707`):
    `nonempty_measurableSigmaModalAlgebra_iff_isPointwiseMeasurablyCompact`.
  - Example 5.7 (`aiml.tex:709-721`): `natUniversalMMS`,
    `not_isPointwiseMeasurablyCompact_natUniversalMMS`.
  - Theorem 5.8 (`aiml.tex:723-734`): `ksigma_sound_mms`, `mls_sound_pmms`.

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib

namespace Papers.arxiv_2606_31862

/-! ### Modal measurable spaces and models -/

/-- A *modal measurable space* $\mathfrak{F} = (X, R, \Sigma)$ consists of a carrier type $X$, a
binary accessibility relation $R$ on $X$, and a modal $\sigma$-field $\Sigma$ on $(X, R)$ (a
$\sigma$-algebra of subsets of $X$ closed under $\ddiamond$). -/
structure ModalMeasurableSpace where
  /-- Underlying state space $X$. -/
  Carrier : Type
  /-- Accessibility relation $R$ on $X$. -/
  rel : Carrier → Carrier → Prop
  /-- Modal $\sigma$-field $\Sigma$ of measurable subsets of $X$. -/
  field : ModalSigmaField rel

namespace ModalMeasurableSpace

/-- Underlying Mathlib `MeasurableSpace` of a modal measurable space. -/
@[instance_reducible]
def toMeasurableSpace (F : ModalMeasurableSpace) : MeasurableSpace F.Carrier :=
  F.field.toMeasurableSpace

/-- Construct a `ModalMeasurableSpace` from a `MeasurableSpace X` whose measurable sets are
closed under `KripkeFrame.diamondRel R`. -/
def ofMeasurableSpace {X : Type} (R : X → X → Prop) (m : MeasurableSpace X)
    (hdiam : ∀ s : Set X, @MeasurableSet X m s → @MeasurableSet X m (KripkeFrame.diamondRel R s)) :
    ModalMeasurableSpace where
  Carrier := X
  rel := R
  field := ModalSigmaField.ofMeasurableSpace m hdiam

/-- The *complex algebra* $\mathfrak{F}^+ = (\Sigma, \ddiamond)$ of a modal measurable space
$\mathfrak{F} = (X, R, \Sigma)$, carrying a canonical `SigmaModalAlgebra` structure. -/
abbrev ComplexAlgebra (F : ModalMeasurableSpace) : Type :=
  F.field

end ModalMeasurableSpace

/-- A *modal measurable model* $\mathfrak{M} = (\mathfrak{F}, V)$ consists of a modal measurable
space $\mathfrak{F}$ and a measurable valuation $V : \mathbb{N} \to \Sigma$. -/
structure ModalMeasurableModel where
  /-- Underlying modal measurable space $\mathfrak{F}$. -/
  space : ModalMeasurableSpace
  /-- Valuation assigning a measurable set $V(p) \in \Sigma$ to each propositional variable $p$. -/
  val : ℕ → space.field

/-- Semantic interpretation $\llbracket \varphi \rrbracket^{\mathfrak{M}} \subseteq X$ of an
$\mathcal{L}_\sigma$-formula in a modal measurable model $\mathfrak{M}$. -/
def truthSet (M : ModalMeasurableModel) : Formula → Set M.space.Carrier
  | .var p => (M.val p : Set M.space.Carrier)
  | .neg φ => (truthSet M φ)ᶜ
  | .bigOr φ => ⋃ n : ℕ, truthSet M (φ n)
  | .diamond φ => KripkeFrame.diamondRel M.space.rel (truthSet M φ)

@[simp]
lemma truthSet_var (M : ModalMeasurableModel) (p : ℕ) :
    truthSet M (.var p) = (M.val p : Set M.space.Carrier) := rfl

@[simp]
lemma truthSet_neg (M : ModalMeasurableModel) (φ : Formula) :
    truthSet M (.neg φ) = (truthSet M φ)ᶜ := rfl

@[simp]
lemma truthSet_bigOr (M : ModalMeasurableModel) (φ : ℕ → Formula) :
    truthSet M (.bigOr φ) = ⋃ n : ℕ, truthSet M (φ n) := rfl

@[simp]
lemma truthSet_diamond (M : ModalMeasurableModel) (φ : Formula) :
    truthSet M (.diamond φ) = KripkeFrame.diamondRel M.space.rel (truthSet M φ) := rfl

/-- **Lemma 5.2**: For every modal measurable model $\mathfrak{M}$ and every formula
$\varphi \in \mathcal{L}_\sigma$, the truth set $\llbracket \varphi \rrbracket^{\mathfrak{M}}$
is measurable. -/
theorem truthSet_mem (M : ModalMeasurableModel) (φ : Formula) :
    truthSet M φ ∈ M.space.field := by
  induction φ with
  | var p => exact (M.val p).2
  | neg ψ ih => exact M.space.field.compl_mem ih
  | bigOr ψ ih => exact M.space.field.iUnion_mem _ ih
  | diamond ψ ih => exact M.space.field.diamondRel_mem ih

/-- Semantic truth sets coincide with algebraic evaluation in the complex algebra
$\mathfrak{F}^+ = (\Sigma, \ddiamond)$. -/
theorem truthSet_eq_coe_eval (M : ModalMeasurableModel) (φ : Formula) :
    truthSet M φ =
      ((φ.eval (α := M.space.ComplexAlgebra) M.val : M.space.field) : Set M.space.Carrier) := by
  induction φ with
  | var p => rfl
  | neg ψ ih =>
    rw [truthSet_neg, ih, Formula.eval_neg, ModalSigmaField.coe_compl]
  | bigOr ψ ih =>
    rw [truthSet_bigOr, Formula.eval_bigOr, ModalSigmaField.coe_csup]
    exact Set.iUnion_congr ih
  | diamond ψ ih =>
    rw [truthSet_diamond, ih, Formula.eval_diamond, ModalSigmaField.coe_diamond]

/-- Validity of $\varphi$ on a modal measurable space $\mathfrak{F}$:
$\llbracket \varphi \rrbracket^{(\mathfrak{F}, V)} = X$ for every measurable valuation $V$. -/
def MMSValidOn (F : ModalMeasurableSpace) (φ : Formula) : Prop :=
  ∀ V : ℕ → F.field, truthSet ⟨F, V⟩ φ = Set.univ

/-- Validity of a set of axioms $\mathrm{Ax}$ on a modal measurable space $\mathfrak{F}$. -/
def MMSSetValidOn (F : ModalMeasurableSpace) (Ax : Set Formula) : Prop :=
  ∀ φ ∈ Ax, MMSValidOn F φ

/-- Validity of $\varphi$ across all modal measurable spaces validating $\mathrm{Ax}$. -/
def MMSValid (Ax : Set Formula) (φ : Formula) : Prop :=
  ∀ F : ModalMeasurableSpace, MMSSetValidOn F Ax → MMSValidOn F φ

/-- Validity of $\varphi$ on a modal measurable space coincides with algebraic validity in its
complex $\sigma$-modal algebra $\mathfrak{F}^+$. -/
theorem mmsValidOn_iff_algValid_complexAlgebra (F : ModalMeasurableSpace) (φ : Formula) :
    MMSValidOn F φ ↔ AlgValid F.ComplexAlgebra φ := by
  refine ⟨fun h V ↦ ?_, fun h V ↦ ?_⟩
  · apply Subtype.ext
    rw [ModalSigmaField.coe_top, ← truthSet_eq_coe_eval ⟨F, V⟩ φ]
    exact h V
  · rw [truthSet_eq_coe_eval ⟨F, V⟩ φ, h V, ModalSigmaField.coe_top]

/-! ### Pointwise measurable compactness (`lem:ls` and Example 5.7) -/

/-- A subset $D \subseteq X$ of a measurable space $(X, \Sigma)$ is *measurably compact* if
every countable measurable cover of $X$ admits a finite subcollection covering $D$. -/
def IsMeasurablyCompact {X : Type*} (S : Set (Set X)) (D : Set X) : Prop :=
  ∀ C : ℕ → Set X, (∀ n : ℕ, C n ∈ S) → (⋃ n : ℕ, C n) = Set.univ →
    ∃ s : Finset ℕ, D ⊆ ⋃ n ∈ s, C n

/-- A modal measurable space $\mathfrak{F} = (X, R, \Sigma)$ is *pointwise measurably compact*
if $R[x] = \{y \in X \mid x R y\}$ is measurably compact for every $x \in X$. -/
def IsPointwiseMeasurablyCompact (F : ModalMeasurableSpace) : Prop :=
  ∀ x : F.Carrier, IsMeasurablyCompact F.field {y : F.Carrier | F.rel x y}

/-- Validity of $\varphi$ across all pointwise measurably compact modal measurable spaces
validating $\mathrm{Ax}$. -/
def PMMSValid (Ax : Set Formula) (φ : Formula) : Prop :=
  ∀ F : ModalMeasurableSpace,
    IsPointwiseMeasurablyCompact F → MMSSetValidOn F Ax → MMSValidOn F φ

/-- **Lemma 5.6 (`lem:ls`)**: For a modal measurable space $\mathfrak{F} = (X, R, \Sigma)$, the
complex algebra $\mathfrak{F}^+$ is a measurable $\sigma$-modal algebra if and only if
$\mathfrak{F}$ is pointwise measurably compact. -/
theorem nonempty_measurableSigmaModalAlgebra_iff_isPointwiseMeasurablyCompact
    (F : ModalMeasurableSpace) :
    (∃ m : MeasurableSigmaModalAlgebra F.ComplexAlgebra,
      m.toSigmaModalAlgebra = F.field.instSigmaModalAlgebra) ↔
      IsPointwiseMeasurablyCompact F := by
  refine ⟨fun ⟨m, hm⟩ x C hC_mem hC_univ ↦ ?_, fun hpmc ↦ ?_⟩
  · let a : ℕ → F.ComplexAlgebra :=
      Nat.rec (motive := fun _ ↦ F.ComplexAlgebra) ⊤
        (fun n ih ↦ ih ⊓ ⟨(C n)ᶜ, F.field.compl_mem (hC_mem n)⟩)
    have ha_coe : ∀ n : ℕ, (a n).1 = (⋃ k ∈ Finset.range n, C k)ᶜ := by
      intro n
      induction n with
      | zero => simp [a]
      | succ n ih =>
        change ((a n ⊓ ⟨(C n)ᶜ, F.field.compl_mem (hC_mem n)⟩ : F.field) : Set F.Carrier) = _
        rw [ModalSigmaField.coe_inf, ih, Finset.range_add_one, Finset.set_biUnion_insert,
          Set.compl_union, Set.inter_comm]
    have ha_bot : SigmaBooleanAlgebra.cinf a = ⊥ := by
      apply Subtype.ext
      rw [ModalSigmaField.coe_cinf, ModalSigmaField.coe_bot]
      ext y
      simp only [ha_coe, Set.mem_iInter, Set.mem_compl_iff, Set.mem_iUnion, exists_prop,
        Finset.mem_range, not_exists, not_and, Set.mem_empty_iff_false, iff_false, not_forall]
      have hy : y ∈ ⋃ n : ℕ, C n := by
        rw [hC_univ]
        trivial
      obtain ⟨k, hyk⟩ := Set.mem_iUnion.mp hy
      exact ⟨k + 1, k, Nat.lt_succ_self k, fun h ↦ h hyk⟩
    have hdiam_bot : SigmaBooleanAlgebra.cinf (fun n ↦ ModalAlgebra.diamond (a n)) = ⊥ := by
      have ha_anti : Antitone a := antitone_nat_of_succ_le fun n ↦ inf_le_left
      cases m with
      | mk h_idc =>
        cases hm
        exact h_idc a ha_anti ha_bot
    have hx_not : x ∉ ⋂ n : ℕ, KripkeFrame.diamondRel F.rel (a n).1 := by
      have hcoe : (⋂ n : ℕ, KripkeFrame.diamondRel F.rel (a n).1) = ∅ := by
        have h1 := congrArg (fun S : F.field ↦ S.1) hdiam_bot
        simpa [ModalSigmaField.coe_cinf, ModalSigmaField.coe_diamond] using h1
      rw [hcoe]
      exact Set.notMem_empty x
    obtain ⟨n, hxn⟩ := not_forall.mp (Set.mem_iInter.not.mp hx_not)
    refine ⟨Finset.range n, fun y hxy ↦ ?_⟩
    by_contra hy_not
    apply hxn
    refine ⟨y, ?_, hxy⟩
    rw [ha_coe]
    exact hy_not
  · refine ⟨{ toSigmaModalAlgebra := F.field.instSigmaModalAlgebra
              cinf_diamond_eq_bot_of_antitone := fun a hant hbot ↦ ?_ }, rfl⟩
    apply Subtype.ext
    rw [ModalSigmaField.coe_cinf, ModalSigmaField.coe_bot]
    ext x
    simp only [ModalSigmaField.coe_diamond, Set.mem_iInter, KripkeFrame.mem_diamondRel_iff,
      Set.mem_empty_iff_false, iff_false, not_forall, not_exists, not_and]
    let C : ℕ → Set F.Carrier := fun n ↦ (a n : Set F.Carrier)ᶜ
    have hC_mem : ∀ n : ℕ, C n ∈ F.field := fun n ↦ F.field.compl_mem (a n).2
    have hC_univ : (⋃ n : ℕ, C n) = Set.univ := by
      have hcoe := congrArg (fun S : F.field ↦ S.1) hbot
      rw [ModalSigmaField.coe_cinf, ModalSigmaField.coe_bot] at hcoe
      rw [← Set.compl_iInter, hcoe, Set.compl_empty]
    obtain ⟨s, hs⟩ := hpmc x C hC_mem hC_univ
    by_cases hs_ne : s.Nonempty
    · let m := s.max' hs_ne
      refine ⟨m, fun y hym hxy ↦ ?_⟩
      obtain ⟨k, hks, hyk⟩ := Set.mem_iUnion₂.mp (hs hxy)
      have hkm : k ≤ m := Finset.le_max' s k hks
      exact hyk (hant hkm hym)
    · rw [Finset.not_nonempty_iff_eq_empty] at hs_ne
      refine ⟨0, fun y _ hxy ↦ ?_⟩
      have hmem := hs hxy
      simp [hs_ne] at hmem

/-- **Example 5.7**: The modal measurable space $(\omega, R_{\mathrm{univ}}, \mathcal{P}(\omega))$
on $\mathbb{N}$ with universal accessibility relation $x R y$ for all $x, y$. -/
def natUniversalMMS : ModalMeasurableSpace where
  Carrier := ℕ
  rel _ _ := True
  field :=
    { carrier := Set.univ
      univ_mem' := trivial
      compl_mem' := fun _ _ ↦ trivial
      iUnion_mem' := fun _ _ ↦ trivial
      diamondRel_mem' := fun _ _ ↦ trivial }

/-- **Example 5.7**: `natUniversalMMS` is not pointwise measurably compact, witnessed at $0$ by
the singleton cover $\{\{n\} \mid n \in \mathbb{N}\}$. -/
theorem not_isPointwiseMeasurablyCompact_natUniversalMMS :
    ¬ IsPointwiseMeasurablyCompact natUniversalMMS := by
  intro hpmc
  obtain ⟨s, hs⟩ := hpmc (0 : ℕ)
    (fun n : ℕ ↦ ({n} : Set ℕ))
    (fun _ ↦ trivial) (by ext k; exact ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.mpr ⟨k, rfl⟩⟩)
  let m := (s.sup id) + 1
  have hm_mem :
      (m : ℕ) ∈ ({y : natUniversalMMS.Carrier | natUniversalMMS.rel (0 : ℕ) y}) :=
    trivial
  obtain ⟨k, hks, hmk⟩ := Set.mem_iUnion₂.mp (hs hm_mem)
  change m = k at hmk
  have hle : k ≤ s.sup id := Finset.le_sup (f := id) hks
  omega

/-! ### Soundness for modal measurable spaces (Theorem 5.8) -/

/-- **Theorem 5.8(1)**: $\mathsf{K}_\sigma \oplus \mathrm{Ax}$ is sound with respect to the class
of all modal measurable spaces validating $\mathrm{Ax}$. -/
theorem ksigma_sound_mms {Ax : Set Formula} {φ : Formula}
    (h : KSigmaProvable Ax φ) : MMSValid Ax φ := by
  intro F hAx
  rw [mmsValidOn_iff_algValid_complexAlgebra]
  refine ksigma_sound h F.ComplexAlgebra fun ψ hψ ↦ ?_
  rw [← mmsValidOn_iff_algValid_complexAlgebra]
  exact hAx ψ hψ

/-- **Theorem 5.8(2)**: $\mathsf{MLS} \oplus \mathrm{Ax}$ is sound with respect to the class
of pointwise measurably compact modal measurable spaces validating $\mathrm{Ax}$. -/
theorem mls_sound_pmms {Ax : Set Formula} {φ : Formula}
    (h : MLSProvable Ax φ) : PMMSValid Ax φ := by
  intro F hpmc hAx
  obtain ⟨m, hm⟩ :=
    (nonempty_measurableSigmaModalAlgebra_iff_isPointwiseMeasurablyCompact F).mpr hpmc
  rw [mmsValidOn_iff_algValid_complexAlgebra]
  have hvalid : @AlgValid F.ComplexAlgebra m.toSigmaModalAlgebra φ := by
    refine @mls_sound Ax φ h F.ComplexAlgebra m fun ψ hψ ↦ ?_
    have hψ_valid := (mmsValidOn_iff_algValid_complexAlgebra F ψ).mp (hAx ψ hψ)
    rwa [hm]
  rwa [hm] at hvalid

end Papers.arxiv_2606_31862

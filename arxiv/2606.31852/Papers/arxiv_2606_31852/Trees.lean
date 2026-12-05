module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajab Aghamov, Andrey Kudinov, Maik Thanh
   Nguyen, and Jakob Piribauer, "On Modal Logics of Full Products of Neighborhood Frames",
   arXiv:2606.31852, https://arxiv.org/abs/2606.31852 (EPTCS 447, 2026, pp. 1-15, DOI:
   https://doi.org/10.4204/EPTCS.447.1). Original paper copyright (c) 2026 Aghamov, Kudinov,
   Nguyen & Piribauer, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31852.Defs
public import PaperLib.Logic.NeighborhoodModal.CanonicalModel

/-!
# Finite Model Property and Infinite-Tree Kripke Completeness (`arXiv:2606.31852`)

Finite model property for $\mathsf{T}_3\mathsf{m}$ and $\mathsf{D}_3\mathsf{m}$, together with the
countably branching infinite trees $T_\omega^r$, $T_\omega^i$, $T_{\omega, 3}^r$, and
$T_{\omega, 3}^i$ and Kripke soundness and completeness of $\mathbf{T}$, $\mathbf{D}$,
$\mathsf{T}_3\mathsf{m}$, and $\mathsf{D}_3\mathsf{m}$ with respect to them.

## Main declarations

- `MultiModal.logicT3m_fmp`, `MultiModal.logicD3m_fmp`,
  `MultiModal.mem_logicT3m_iff_validOnFiniteFrames`,
  `MultiModal.mem_logicD3m_iff_validOnFiniteFrames`: finite model property for
  $\mathsf{T}_3\mathsf{m}$ and $\mathsf{D}_3\mathsf{m}$ over any propositional variable type `P`.
- `MultiModal.treeTr`, `MultiModal.treeTi`: reflexive and irreflexive infinitely branching
  infinite-depth trees on `List ℕ`.
- `MultiModal.logicUniT_eq_treeTr_logic`, `MultiModal.logicUniD_eq_treeTi_logic`: soundness and
  completeness of $\mathbf{T}$ with respect to $T_\omega^r$ and of $\mathbf{D}$ with respect to
  $T_\omega^i$.
- `MultiModal.treeTsc`, `MultiModal.treeTim`: trimodal reflexive and irreflexive infinitely
  branching infinite-depth trees on `List (ℕ × Fin 3)` validating $\mathsf{T}_3\mathsf{m}$ and
  $\mathsf{D}_3\mathsf{m}$.
- `MultiModal.logicT3m_eq_treeTsc_logic`, `MultiModal.logicD3m_eq_treeTim_logic`: soundness and
  completeness of $\mathsf{T}_3\mathsf{m}$ with respect to $T_{\omega, 3}^r$ and of
  $\mathsf{D}_3\mathsf{m}$ with respect to $T_{\omega, 3}^i$.

## Source correspondence

- `sections/Kripkecompleteness.tex` (`\label{prop:fmp}`, lines
  17–87): `MultiModal.logicT3m_fmp`, `MultiModal.logicD3m_fmp`,
  `MultiModal.mem_logicT3m_iff_validOnFiniteFrames`,
  `MultiModal.mem_logicD3m_iff_validOnFiniteFrames`.
- `sections/Kripkecompleteness.tex` (`\label{prop:Tsoundcomplete}`,
  lines 90–115): `MultiModal.treeTr`, `MultiModal.treeTi`,
  `MultiModal.logicUniT_eq_treeTr_logic`, `MultiModal.logicUniD_eq_treeTi_logic`.
- `sections/Kripkecompleteness.tex`
  (`\label{thm:Kripkecompleteness}`, lines 121–299): `MultiModal.treeTsc`, `MultiModal.treeTim`,
  `MultiModal.logicT3m_eq_treeTsc_logic`, `MultiModal.logicD3m_eq_treeTim_logic`.

## Formalization Notes

None.
-/

@[expose] public section

universe v w

namespace MultiModal

section IsEmptyHelpers

private lemma box_neg_of_neg_of_axiomD_bot {I : Type*} {P : Type v}
    {Λ : Set (Formula I P)} (hΛ : IsNormalLogic Λ)
    {i : I} (hD : Formula.axiomD i .bot ∈ Λ) {ψ : Formula I P} (hψ : ψ.neg ∈ Λ) :
    (Formula.box i ψ).neg ∈ Λ := by
  have himp : ψ.imp .bot ∈ Λ := hΛ.mp hψ (hΛ.taut _ fun v ↦ by
    simp only [Formula.propEval_imp, Formula.propEval_neg, Formula.propEval_bot]
    exact fun hn h ↦ hn h)
  have hbox : (Formula.box i ψ).imp (Formula.box i .bot) ∈ Λ := hΛ.mem_box_mono i himp
  have hboxTop : Formula.box i (.neg .bot) ∈ Λ :=
    hΛ.nec i (hΛ.taut (.neg .bot) fun v ↦ by simp)
  have hnotBoxBot : (Formula.box i .bot).neg ∈ Λ := by
    have hD' : (Formula.box i .bot).imp (.neg (Formula.box i (.neg .bot))) ∈ Λ := hD
    exact hΛ.mp hboxTop (hΛ.mp hD' (hΛ.taut _ fun v ↦ by
      simp only [Formula.propEval_imp, Formula.propEval_neg, Formula.propEval_box]
      exact fun h1 h2 hn ↦ h1 hn h2))
  exact hΛ.mp hnotBoxBot (hΛ.mp hbox (hΛ.taut _ fun v ↦ by
    simp only [Formula.propEval_imp, Formula.propEval_neg, Formula.propEval_box]
    exact fun h1 h2 ha ↦ h2 (h1 ha)))

private lemma mem_or_neg_mem_of_isEmpty {I : Type*} {P : Type v} [IsEmpty P]
    {Λ : Set (Formula I P)} (hΛ : IsNormalLogic Λ)
    (hD : ∀ i : I, Formula.axiomD i .bot ∈ Λ) :
    ∀ φ : Formula I P, φ ∈ Λ ∨ φ.neg ∈ Λ := by
  intro φ
  induction φ with
  | bot => exact Or.inr (hΛ.taut (.neg .bot) fun v ↦ by simp)
  | var p => exact (IsEmpty.false p).elim
  | neg ψ ih =>
    rcases ih with h | h
    · exact Or.inr (hΛ.mp h (hΛ.taut _ fun v ↦ by
        simp only [Formula.propEval_imp, Formula.propEval_neg]; exact fun a hn ↦ hn a))
    · exact Or.inl h
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    rcases ih₁ with h₁ | h₁
    · rcases ih₂ with h₂ | h₂
      · exact Or.inl (hΛ.mem_and_intro h₁ h₂)
      · exact Or.inr (hΛ.mp h₂ (hΛ.taut _ fun v ↦ by
          simp only [Formula.propEval_imp, Formula.propEval_neg, Formula.propEval_and]
          exact fun hn h ↦ hn h.2))
    · exact Or.inr (hΛ.mp h₁ (hΛ.taut _ fun v ↦ by
        simp only [Formula.propEval_imp, Formula.propEval_neg, Formula.propEval_and]
        exact fun hn h ↦ hn h.1))
  | box i ψ ih =>
    rcases ih with h | h
    · exact Or.inl (hΛ.nec i h)
    · exact Or.inr (box_neg_of_neg_of_axiomD_bot hΛ (hD i) h)

end IsEmptyHelpers

section FiniteModelProperty

/-! ### Finite Model Property for $\mathsf{T}_3\mathsf{m}$ and $\mathsf{D}_3\mathsf{m}$ -/

/-- Finite countermodel property for $\mathsf{T}_3\mathsf{m}$: every non-theorem of
$\mathsf{T}_3\mathsf{m}$ is refuted on a finite Kripke frame validating $\mathsf{T}_3\mathsf{m}$. -/
theorem logicT3m_fmp {P : Type v} {φ : Formula (Fin 3) P}
    (hφ : φ ∉ (logicT3m : Set (Formula (Fin 3) P))) :
    ∃ F : KripkeFrame.{0, 0} (Fin 3), Finite F.World ∧
      (∀ i : Fin 3, ∀ x : F.World, (x, x) ∈ F.rel i) ∧
      ((F.rel 1).comp (F.rel 2) ⊆ F.rel 0 ∧ (F.rel 2).comp (F.rel 1) ⊆ F.rel 0) ∧
      (logicT3m : Set (Formula (Fin 3) P)) ⊆ F.logic ∧ ¬ φ.KripkeValidOnFrame F.rel := by
  by_cases hP : Nonempty P
  · obtain ⟨p⟩ := hP
    rw [logicT3m_eq_logicAdd_var p] at hφ ⊢
    obtain ⟨F, hfin, hrefl, hmix, hlog, hnot⟩ := exists_finite_countermodel_trimodalT_mix p hφ
    exact ⟨F, hfin, hrefl, hmix, hlog, hnot⟩
  · have : IsEmpty P := not_nonempty_iff.mp hP
    let F : KripkeFrame.{0, 0} (Fin 3) :=
      { World := Unit, nonempty := ⟨()⟩, rel := fun _ ↦ Set.univ }
    have hlog : (logicT3m : Set (Formula (Fin 3) P)) ⊆ F.logic := by
      rw [logicT3m_def, logicAddSet_def]
      refine normalLogicClosure_minimal ?_ F.isNormalLogic_logic
      rintro ψ (hψ | ⟨χ, rfl⟩)
      · rw [logicFusion_def] at hψ
        refine normalLogicClosure_minimal (fun _ hmem ↦ ?_) F.isNormalLogic_logic hψ
        rcases Set.mem_iUnion.mp hmem with ⟨i, θ, hθ, rfl⟩
        rw [KripkeFrame.mem_logic_iff, Formula.kripkeValidOnFrame_mapModality_iff]
        have hT : (logicUniT : Set (Formula Unit P)) ⊆
            kripkeFrameLogic (fun _ : Unit ↦ F.rel i) := by
          rw [logicUniT_def]
          refine normalLogicClosure_minimal ?_
            (isNormalLogic_kripkeFrameLogic (fun _ : Unit ↦ F.rel i))
          rintro _ ⟨η, rfl⟩
          exact Formula.kripkeValidOnFrame_axiomT_of_refl
            (R := fun _ : Unit ↦ F.rel i) (i := ()) (fun _ ↦ Set.mem_univ _) η
        exact hT hθ
      · exact Formula.kripkeValidOnFrame_axiomMix_of_comp_subset
          (fun ⟨_, _⟩ _ ↦ Set.mem_univ _) (fun ⟨_, _⟩ _ ↦ Set.mem_univ _) χ
    have hD : ∀ i : Fin 3, Formula.axiomD i (.bot : Formula (Fin 3) P) ∈ logicT3m := fun i ↦
      logicD3m_subset_logicT3m (axiomD_mem_logicD3m i .bot)
    rcases mem_or_neg_mem_of_isEmpty isNormalLogic_logicT3m hD φ with hin | hneg
    · exact (hφ hin).elim
    · refine ⟨F, inferInstance, fun _ _ ↦ Set.mem_univ _,
        ⟨fun _ _ ↦ Set.mem_univ _, fun _ _ ↦ Set.mem_univ _⟩, hlog, fun hval ↦ ?_⟩
      have hsat := (Formula.kripkeSatisfies_neg).mp (hlog hneg (fun p ↦ (IsEmpty.false p).elim) ())
      exact hsat (hval (fun p ↦ (IsEmpty.false p).elim) ())

/-- Finite model property for $\mathsf{T}_3\mathsf{m}$: a formula belongs to
$\mathsf{T}_3\mathsf{m}$ iff it is valid on all finite Kripke frames validating
$\mathsf{T}_3\mathsf{m}$. -/
theorem mem_logicT3m_iff_validOnFiniteFrames {P : Type v} (φ : Formula (Fin 3) P) :
    φ ∈ (logicT3m : Set (Formula (Fin 3) P)) ↔
      ∀ F : KripkeFrame.{0, w} (Fin 3), Finite F.World →
        (logicT3m : Set (Formula (Fin 3) P)) ⊆ F.logic → φ.KripkeValidOnFrame F.rel := by
  refine ⟨fun hφ F _ hF ↦ hF hφ, fun hall ↦ ?_⟩
  by_contra hnot
  obtain ⟨F₀, _, _, _, hlog₀, hn₀⟩ := logicT3m_fmp hnot
  let Fw : KripkeFrame.{0, w} (Fin 3) := F₀.ulift.{0, 0, w}
  have hlogw : (logicT3m : Set (Formula (Fin 3) P)) ⊆ Fw.logic := by
    rw [KripkeFrame.logic_ulift]; exact hlog₀
  have hvalw := hall Fw (Finite.of_equiv F₀.World Equiv.ulift.symm) hlogw
  change φ ∈ (Fw.logic : Set (Formula (Fin 3) P)) at hvalw
  rw [KripkeFrame.logic_ulift] at hvalw
  exact hn₀ hvalw

/-- Finite countermodel property for $\mathsf{D}_3\mathsf{m}$: every non-theorem of
$\mathsf{D}_3\mathsf{m}$ is refuted on a finite Kripke frame validating $\mathsf{D}_3\mathsf{m}$. -/
theorem logicD3m_fmp {P : Type v} {φ : Formula (Fin 3) P}
    (hφ : φ ∉ (logicD3m : Set (Formula (Fin 3) P))) :
    ∃ F : KripkeFrame.{0, 0} (Fin 3), Finite F.World ∧
      (∀ i : Fin 3, ∀ x : F.World, ∃ y : F.World, (x, y) ∈ F.rel i) ∧
      ((F.rel 1).comp (F.rel 2) ⊆ F.rel 0 ∧ (F.rel 2).comp (F.rel 1) ⊆ F.rel 0) ∧
      (logicD3m : Set (Formula (Fin 3) P)) ⊆ F.logic ∧ ¬ φ.KripkeValidOnFrame F.rel := by
  by_cases hP : Nonempty P
  · obtain ⟨p⟩ := hP
    rw [logicD3m_eq_logicAdd_var p] at hφ ⊢
    obtain ⟨F, hfin, hser, hmix, hlog, hnot⟩ := exists_finite_countermodel_trimodalD_mix p hφ
    exact ⟨F, hfin, hser, hmix, hlog, hnot⟩
  · have : IsEmpty P := not_nonempty_iff.mp hP
    rw [← logicT3m_eq_logicD3m_of_isEmpty] at hφ ⊢
    obtain ⟨F, hfin, hrefl, hmix, hlog, hnot⟩ := logicT3m_fmp hφ
    exact ⟨F, hfin, fun i x ↦ ⟨x, hrefl i x⟩, hmix, hlog, hnot⟩

/-- Finite model property for $\mathsf{D}_3\mathsf{m}$: a formula belongs to
$\mathsf{D}_3\mathsf{m}$ iff it is valid on all finite Kripke frames validating
$\mathsf{D}_3\mathsf{m}$. -/
theorem mem_logicD3m_iff_validOnFiniteFrames {P : Type v} (φ : Formula (Fin 3) P) :
    φ ∈ (logicD3m : Set (Formula (Fin 3) P)) ↔
      ∀ F : KripkeFrame.{0, w} (Fin 3), Finite F.World →
        (logicD3m : Set (Formula (Fin 3) P)) ⊆ F.logic → φ.KripkeValidOnFrame F.rel := by
  refine ⟨fun hφ F _ hF ↦ hF hφ, fun hall ↦ ?_⟩
  by_contra hnot
  obtain ⟨F₀, _, _, _, hlog₀, hn₀⟩ := logicD3m_fmp hnot
  let Fw : KripkeFrame.{0, w} (Fin 3) := F₀.ulift.{0, 0, w}
  have hlogw : (logicD3m : Set (Formula (Fin 3) P)) ⊆ Fw.logic := by
    rw [KripkeFrame.logic_ulift]; exact hlog₀
  have hvalw := hall Fw (Finite.of_equiv F₀.World Equiv.ulift.symm) hlogw
  change φ ∈ (Fw.logic : Set (Formula (Fin 3) P)) at hvalw
  rw [KripkeFrame.logic_ulift] at hvalw
  exact hn₀ hvalw

end FiniteModelProperty

section UnimodalTrees

variable {W : Type*}

/-! ### Unimodal Infinite Trees $T_\omega^r$ and $T_\omega^i$ -/

/-- The reflexive infinitely branching infinite-depth tree $T_\omega^r$ on `List ℕ`. -/
def treeTr : KripkeFrame.{0, 0} Unit where
  World := List ℕ
  nonempty := ⟨[]⟩
  rel := fun _ ↦ {p : List ℕ × List ℕ | p.2 = p.1 ∨ ∃ u : ℕ, p.2 = p.1 ++ [u]}

lemma treeTr_world : treeTr.World = List ℕ := rfl

lemma treeTr_rel :
    treeTr.rel = fun _ ↦ {p : List ℕ × List ℕ | p.2 = p.1 ∨ ∃ u : ℕ, p.2 = p.1 ++ [u]} := rfl

@[simp, grind =]
theorem mem_treeTr_rel_iff {s t : List ℕ} :
    (s, t) ∈ treeTr.rel () ↔ t = s ∨ ∃ u : ℕ, t = s ++ [u] := Iff.rfl

/-- Every state in `treeTr` is reflexive. -/
theorem treeTr_refl (s : List ℕ) : (s, s) ∈ treeTr.rel () := Or.inl rfl

/-- The irreflexive infinitely branching infinite-depth tree $T_\omega^i$ on `List ℕ`. -/
def treeTi : KripkeFrame.{0, 0} Unit where
  World := List ℕ
  nonempty := ⟨[]⟩
  rel := fun _ ↦ {p : List ℕ × List ℕ | ∃ u : ℕ, p.2 = p.1 ++ [u]}

lemma treeTi_world : treeTi.World = List ℕ := rfl

lemma treeTi_rel :
    treeTi.rel = fun _ ↦ {p : List ℕ × List ℕ | ∃ u : ℕ, p.2 = p.1 ++ [u]} := rfl

@[simp, grind =]
theorem mem_treeTi_rel_iff {s t : List ℕ} :
    (s, t) ∈ treeTi.rel () ↔ ∃ u : ℕ, t = s ++ [u] := Iff.rfl

/-- Every state in `treeTi` has a successor (`treeTi` is serial). -/
theorem treeTi_serial (s : List ℕ) : ∃ t : List ℕ, (s, t) ∈ treeTi.rel () :=
  ⟨s ++ [0], 0, rfl⟩

/-- `treeTi.rel ()` is contained in `treeTr.rel ()`. -/
theorem treeTi_rel_subset_treeTr_rel : treeTi.rel () ⊆ treeTr.rel () :=
  fun _ h ↦ Or.inr h

private noncomputable def uniSuccList (R : SetRel W W) [Finite W] (w : W) : List W := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  exact (Finset.univ.filter (fun v ↦ (w, v) ∈ R)).toList

private lemma mem_uniSuccList_iff {R : SetRel W W} [Finite W] {w v : W} :
    v ∈ uniSuccList R w ↔ (w, v) ∈ R := by
  classical
  simp [uniSuccList]

private lemma uniSuccList_length_pos {R : SetRel W W} [Finite W]
    (hser : ∀ u : W, ∃ v : W, (u, v) ∈ R) (w : W) : 0 < (uniSuccList R w).length := by
  obtain ⟨v, hv⟩ := hser w
  exact List.length_pos_of_mem (mem_uniSuccList_iff.mpr hv)

private noncomputable def nextUniSucc {R : SetRel W W} [Finite W]
    (hser : ∀ u : W, ∃ v : W, (u, v) ∈ R) (u : W) (n : ℕ) : W :=
  (uniSuccList R u)[n % (uniSuccList R u).length]'(Nat.mod_lt n (uniSuccList_length_pos hser u))

private lemma nextUniSucc_mem_rel {R : SetRel W W} [Finite W]
    (hser : ∀ u : W, ∃ v : W, (u, v) ∈ R) (u : W) (n : ℕ) :
    (u, nextUniSucc hser u n) ∈ R :=
  mem_uniSuccList_iff.mp (List.getElem_mem _)

private lemma exists_nat_nextUniSucc_eq {R : SetRel W W} [Finite W]
    (hser : ∀ u : W, ∃ v : W, (u, v) ∈ R) {u v : W} (huv : (u, v) ∈ R) :
    ∃ n : ℕ, nextUniSucc hser u n = v := by
  obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp (mem_uniSuccList_iff.mpr huv)
  refine ⟨k, ?_⟩
  simp only [nextUniSucc, Nat.mod_eq_of_lt hk]
  exact heq

private noncomputable def unfoldUni {R : SetRel W W} [Finite W]
    (hser : ∀ u : W, ∃ v : W, (u, v) ∈ R) (w : W) (s : List ℕ) : W :=
  s.foldl (fun u n ↦ nextUniSucc hser u n) w

private lemma unfoldUni_append_singleton {R : SetRel W W} [Finite W]
    (hser : ∀ u : W, ∃ v : W, (u, v) ∈ R) (w : W) (s : List ℕ) (n : ℕ) :
    unfoldUni hser w (s ++ [n]) = nextUniSucc hser (unfoldUni hser w s) n := by
  simp [unfoldUni]

private lemma isKripkeBoundedMorphism_unfoldUni_ti {F : KripkeFrame.{0, 0} Unit} [Finite F.World]
    (hser : ∀ u : F.World, ∃ v : F.World, (u, v) ∈ F.rel ()) (w : F.World) :
    IsKripkeBoundedMorphism (treeTi.rel : Unit → SetRel (List ℕ) (List ℕ)) F.rel
      (unfoldUni hser w) := by
  refine ⟨fun ⟨⟩ (s t : List ℕ) hst ↦ ?_, fun ⟨⟩ (s : List ℕ) v hsv ↦ ?_⟩
  · change (s, t) ∈ treeTi.rel () at hst
    rw [mem_treeTi_rel_iff] at hst
    rcases hst with ⟨n, rfl⟩
    rw [unfoldUni_append_singleton]
    exact nextUniSucc_mem_rel hser _ n
  · obtain ⟨n, hn⟩ := exists_nat_nextUniSucc_eq hser hsv
    exact ⟨s ++ [n], mem_treeTi_rel_iff.mpr ⟨n, rfl⟩, by rw [unfoldUni_append_singleton, hn]⟩

private lemma isKripkeBoundedMorphism_unfoldUni_tr {F : KripkeFrame.{0, 0} Unit} [Finite F.World]
    (hrefl : ∀ u : F.World, (u, u) ∈ F.rel ()) (w : F.World) :
    IsKripkeBoundedMorphism (treeTr.rel : Unit → SetRel (List ℕ) (List ℕ)) F.rel
      (unfoldUni (fun u ↦ ⟨u, hrefl u⟩) w) := by
  have hser : ∀ u : F.World, ∃ v : F.World, (u, v) ∈ F.rel () := fun u ↦ ⟨u, hrefl u⟩
  refine ⟨fun ⟨⟩ (s t : List ℕ) hst ↦ ?_, fun ⟨⟩ (s : List ℕ) v hsv ↦ ?_⟩
  · change (s, t) ∈ treeTr.rel () at hst
    rw [mem_treeTr_rel_iff] at hst
    rcases hst with rfl | ⟨n, rfl⟩
    · exact hrefl _
    · rw [unfoldUni_append_singleton]
      exact nextUniSucc_mem_rel hser _ n
  · obtain ⟨n, hn⟩ := exists_nat_nextUniSucc_eq hser hsv
    exact ⟨s ++ [n], mem_treeTr_rel_iff.mpr (Or.inr ⟨n, rfl⟩),
      by rw [unfoldUni_append_singleton, hn]⟩

/-- Unfolding from a root `w` of a finite serial unimodal Kripke frame `F` gives a Kripke
bounded morphism `treeTi → F` mapping `[]` to `w`. -/
theorem exists_kripkeBoundedMorphism_treeTi {F : KripkeFrame.{0, 0} Unit} [Finite F.World]
    (hser : ∀ u : F.World, ∃ v : F.World, (u, v) ∈ F.rel ()) (w : F.World) :
    ∃ f : List ℕ → F.World, f [] = w ∧
      IsKripkeBoundedMorphism (treeTi.rel : Unit → SetRel (List ℕ) (List ℕ)) F.rel f :=
  ⟨unfoldUni hser w, rfl, isKripkeBoundedMorphism_unfoldUni_ti hser w⟩

/-- Unfolding from a root `w` of a finite reflexive unimodal Kripke frame `F` gives a Kripke
bounded morphism `treeTr → F` mapping `[]` to `w`. -/
theorem exists_kripkeBoundedMorphism_treeTr {F : KripkeFrame.{0, 0} Unit} [Finite F.World]
    (hrefl : ∀ u : F.World, (u, u) ∈ F.rel ()) (w : F.World) :
    ∃ f : List ℕ → F.World, f [] = w ∧
      IsKripkeBoundedMorphism (treeTr.rel : Unit → SetRel (List ℕ) (List ℕ)) F.rel f :=
  ⟨unfoldUni (fun u ↦ ⟨u, hrefl u⟩) w, rfl, isKripkeBoundedMorphism_unfoldUni_tr hrefl w⟩

/-- Soundness of $\mathbf{T}$ with respect to $T_\omega^r$: $\mathbf{T} \subseteq
\mathrm{Log}(T_\omega^r)$. -/
theorem logicUniT_subset_treeTr_logic {P : Type v} :
    (logicUniT : Set (Formula Unit P)) ⊆ treeTr.logic := by
  rw [logicUniT_def]
  refine normalLogicClosure_minimal ?_ treeTr.isNormalLogic_logic
  rintro _ ⟨ψ, rfl⟩
  exact Formula.kripkeValidOnFrame_axiomT_of_refl treeTr_refl ψ

/-- Soundness and completeness of $\mathbf{T}$ with respect to $T_\omega^r$:
$\mathbf{T} = \mathrm{Log}(T_\omega^r)$. -/
theorem logicUniT_eq_treeTr_logic {P : Type v} :
    (logicUniT : Set (Formula Unit P)) = treeTr.logic := by
  refine Set.Subset.antisymm logicUniT_subset_treeTr_logic fun φ hφ ↦ ?_
  rw [mem_logicUniT_iff_validOnFiniteReflFrames.{v, 0}]
  intro F hfin hrefl V w
  have : Finite F.World := hfin
  obtain ⟨f, hnil, hbm⟩ := exists_kripkeBoundedMorphism_treeTr hrefl w
  rw [← hnil, ← hbm.satisfies_iff V [] φ]
  exact hφ (fun p ↦ f ⁻¹' V p) []

/-- Soundness of $\mathbf{D}$ with respect to $T_\omega^i$: $\mathbf{D} \subseteq
\mathrm{Log}(T_\omega^i)$. -/
theorem logicUniD_subset_treeTi_logic {P : Type v} :
    (logicUniD : Set (Formula Unit P)) ⊆ treeTi.logic := by
  rw [logicUniD_def]
  refine normalLogicClosure_minimal ?_ treeTi.isNormalLogic_logic
  rintro _ ⟨ψ, rfl⟩
  exact Formula.kripkeValidOnFrame_axiomD_of_serial treeTi_serial ψ

/-- Soundness and completeness of $\mathbf{D}$ with respect to $T_\omega^i$:
$\mathbf{D} = \mathrm{Log}(T_\omega^i)$. -/
theorem logicUniD_eq_treeTi_logic {P : Type v} :
    (logicUniD : Set (Formula Unit P)) = treeTi.logic := by
  refine Set.Subset.antisymm logicUniD_subset_treeTi_logic fun φ hφ ↦ ?_
  rw [mem_logicUniD_iff_validOnFiniteSerialFrames.{v, 0}]
  intro F hfin hser V w
  have : Finite F.World := hfin
  obtain ⟨f, hnil, hbm⟩ := exists_kripkeBoundedMorphism_treeTi hser w
  rw [← hnil, ← hbm.satisfies_iff V [] φ]
  exact hφ (fun p ↦ f ⁻¹' V p) []

end UnimodalTrees

section TrimodalTrees

variable {W : Type*}

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) : P i := by
  rcases i with ⟨_ | _ | _ | n, hn⟩
  · exact h0
  · exact h1
  · exact h2
  · omega

/-! ### Trimodal Infinite Trees $T_{\omega, 3}^r$ and $T_{\omega, 3}^i$ -/

/-- The reflexive infinitely branching infinite-depth trimodal tree $T_{\omega, 3}^r$ on
`List (ℕ × Fin 3)`. -/
def treeTsc : KripkeFrame.{0, 0} (Fin 3) where
  World := List (ℕ × Fin 3)
  nonempty := ⟨[]⟩
  rel := fun i ↦ match i.val with
    | 1 => {p | p.2 = p.1 ∨ ∃ m : ℕ, p.2 = p.1 ++ [(m, 1)]}
    | 2 => {p | p.2 = p.1 ∨ ∃ m : ℕ, p.2 = p.1 ++ [(m, 2)]}
    | _ => {p | p.2 = p.1 ∨ (∃ m : ℕ, p.2 = p.1 ++ [(m, 0)]) ∨
        (∃ m : ℕ, p.2 = p.1 ++ [(m, 1)]) ∨ (∃ m : ℕ, p.2 = p.1 ++ [(m, 2)]) ∨
        (∃ m₁ m₂ : ℕ, p.2 = p.1 ++ [(m₁, 1), (m₂, 2)]) ∨
        (∃ m₁ m₂ : ℕ, p.2 = p.1 ++ [(m₁, 2), (m₂, 1)])}

lemma treeTsc_world : treeTsc.World = List (ℕ × Fin 3) := rfl

lemma treeTsc_rel :
    treeTsc.rel = fun i : Fin 3 ↦ match i.val with
      | 1 => {p : List (ℕ × Fin 3) × List (ℕ × Fin 3) | p.2 = p.1 ∨ ∃ m : ℕ, p.2 = p.1 ++ [(m, 1)]}
      | 2 => {p : List (ℕ × Fin 3) × List (ℕ × Fin 3) | p.2 = p.1 ∨ ∃ m : ℕ, p.2 = p.1 ++ [(m, 2)]}
      | _ => {p : List (ℕ × Fin 3) × List (ℕ × Fin 3) | p.2 = p.1 ∨
          (∃ m : ℕ, p.2 = p.1 ++ [(m, 0)]) ∨
          (∃ m : ℕ, p.2 = p.1 ++ [(m, 1)]) ∨ (∃ m : ℕ, p.2 = p.1 ++ [(m, 2)]) ∨
          (∃ m₁ m₂ : ℕ, p.2 = p.1 ++ [(m₁, 1), (m₂, 2)]) ∨
          (∃ m₁ m₂ : ℕ, p.2 = p.1 ++ [(m₁, 2), (m₂, 1)])} := rfl

@[simp, grind =]
theorem mem_treeTsc_rel_one_iff {s t : List (ℕ × Fin 3)} :
    (s, t) ∈ treeTsc.rel 1 ↔ t = s ∨ ∃ m : ℕ, t = s ++ [(m, 1)] := Iff.rfl

@[simp, grind =]
theorem mem_treeTsc_rel_two_iff {s t : List (ℕ × Fin 3)} :
    (s, t) ∈ treeTsc.rel 2 ↔ t = s ∨ ∃ m : ℕ, t = s ++ [(m, 2)] := Iff.rfl

@[simp, grind =]
theorem mem_treeTsc_rel_zero_iff {s t : List (ℕ × Fin 3)} :
    (s, t) ∈ treeTsc.rel 0 ↔
      t = s ∨ (∃ m : ℕ, t = s ++ [(m, 0)]) ∨
        (∃ m : ℕ, t = s ++ [(m, 1)]) ∨ (∃ m : ℕ, t = s ++ [(m, 2)]) ∨
        (∃ m₁ m₂ : ℕ, t = s ++ [(m₁, 1), (m₂, 2)]) ∨
        (∃ m₁ m₂ : ℕ, t = s ++ [(m₁, 2), (m₂, 1)]) := Iff.rfl

/-- Characterization of `(s, t) ∈ treeTsc.rel 0` matching $R = \{t = s \text{ or } t = s \cdot
(m, 0)\} \cup (R_1 \circ R_2) \cup (R_2 \circ R_1)$. -/
theorem mem_treeTsc_rel_zero_iff_comp {s t : List (ℕ × Fin 3)} :
    (s, t) ∈ treeTsc.rel 0 ↔
      t = s ∨ (∃ m : ℕ, t = s ++ [(m, 0)]) ∨
        (s, t) ∈ (treeTsc.rel 1).comp (treeTsc.rel 2) ∨
        (s, t) ∈ (treeTsc.rel 2).comp (treeTsc.rel 1) := by
  rw [mem_treeTsc_rel_zero_iff]
  constructor
  · rintro (rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m₁, m₂, rfl⟩ | ⟨m₁, m₂, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨m, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨s ++ [(m, 1)], Or.inr ⟨m, rfl⟩, Or.inl rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨s, Or.inl rfl, Or.inr ⟨m, rfl⟩⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨s ++ [(m₁, 1)], Or.inr ⟨m₁, rfl⟩,
        Or.inr ⟨m₂, (List.append_assoc s [(m₁, 1)] [(m₂, 2)]).symm⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨s ++ [(m₁, 2)], Or.inr ⟨m₁, rfl⟩,
        Or.inr ⟨m₂, (List.append_assoc s [(m₁, 2)] [(m₂, 1)]).symm⟩⟩))
  · rintro (rfl | ⟨m, rfl⟩ | ⟨q, h1, h2⟩ | ⟨q, h2, h1⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨m, rfl⟩)
    · rcases mem_treeTsc_rel_one_iff.mp h1 with h1eq | ⟨m₁, h1eq⟩ <;>
        rcases mem_treeTsc_rel_two_iff.mp h2 with h2eq | ⟨m₂, h2eq⟩
      · exact Or.inl (h2eq.trans h1eq)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m₂, by rw [h2eq, h1eq]⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨m₁, by rw [h2eq, h1eq]⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m₁, m₂,
          by rw [h2eq, h1eq, List.append_assoc]; rfl⟩))))
    · rcases mem_treeTsc_rel_two_iff.mp h2 with h2eq | ⟨m₁, h2eq⟩ <;>
        rcases mem_treeTsc_rel_one_iff.mp h1 with h1eq | ⟨m₂, h1eq⟩
      · exact Or.inl (h1eq.trans h2eq)
      · exact Or.inr (Or.inr (Or.inl ⟨m₂, by rw [h1eq, h2eq]⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m₁, by rw [h1eq, h2eq]⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨m₁, m₂,
          by rw [h1eq, h2eq, List.append_assoc]; rfl⟩))))

/-- All three relations of `treeTsc` are reflexive. -/
theorem treeTsc_refl (i : Fin 3) (s : List (ℕ × Fin 3)) : (s, s) ∈ treeTsc.rel i :=
  fin3_cases (P := fun j ↦ (s, s) ∈ treeTsc.rel j)
    (mem_treeTsc_rel_zero_iff.mpr (Or.inl rfl))
    (mem_treeTsc_rel_one_iff.mpr (Or.inl rfl))
    (mem_treeTsc_rel_two_iff.mpr (Or.inl rfl)) i

/-- `treeTsc` satisfies the $(\mathrm{mix})$ frame condition $R_1 \circ R_2 \subseteq R_0$ and
$R_2 \circ R_1 \subseteq R_0$. -/
theorem treeTsc_mix :
    (treeTsc.rel 1).comp (treeTsc.rel 2) ⊆ treeTsc.rel 0 ∧
      (treeTsc.rel 2).comp (treeTsc.rel 1) ⊆ treeTsc.rel 0 :=
  ⟨fun ⟨_, _⟩ h ↦ mem_treeTsc_rel_zero_iff_comp.mpr (Or.inr (Or.inr (Or.inl h))),
   fun ⟨_, _⟩ h ↦ mem_treeTsc_rel_zero_iff_comp.mpr (Or.inr (Or.inr (Or.inr h)))⟩

/-- In `treeTsc`, $R_1 \subseteq R_0$ and $R_2 \subseteq R_0$. -/
theorem treeTsc_rel_one_two_subset_zero :
    treeTsc.rel 1 ⊆ treeTsc.rel 0 ∧ treeTsc.rel 2 ⊆ treeTsc.rel 0 :=
  ⟨fun ⟨_, t⟩ h ↦ treeTsc_mix.1 ⟨t, h, treeTsc_refl 2 t⟩,
   fun ⟨_, t⟩ h ↦ treeTsc_mix.2 ⟨t, h, treeTsc_refl 1 t⟩⟩

/-- The irreflexive infinitely branching infinite-depth trimodal tree $T_{\omega, 3}^i$ on
`List (ℕ × Fin 3)`. -/
def treeTim : KripkeFrame.{0, 0} (Fin 3) where
  World := List (ℕ × Fin 3)
  nonempty := ⟨[]⟩
  rel := fun i ↦ match i.val with
    | 1 => {p | ∃ m : ℕ, p.2 = p.1 ++ [(m, 1)]}
    | 2 => {p | ∃ m : ℕ, p.2 = p.1 ++ [(m, 2)]}
    | _ => {p | (∃ m : ℕ, p.2 = p.1 ++ [(m, 0)]) ∨
        (∃ m₁ m₂ : ℕ, p.2 = p.1 ++ [(m₁, 1), (m₂, 2)]) ∨
        (∃ m₁ m₂ : ℕ, p.2 = p.1 ++ [(m₁, 2), (m₂, 1)])}

lemma treeTim_world : treeTim.World = List (ℕ × Fin 3) := rfl

lemma treeTim_rel :
    treeTim.rel = fun i : Fin 3 ↦ match i.val with
      | 1 => {p : List (ℕ × Fin 3) × List (ℕ × Fin 3) | ∃ m : ℕ, p.2 = p.1 ++ [(m, 1)]}
      | 2 => {p : List (ℕ × Fin 3) × List (ℕ × Fin 3) | ∃ m : ℕ, p.2 = p.1 ++ [(m, 2)]}
      | _ => {p : List (ℕ × Fin 3) × List (ℕ × Fin 3) | (∃ m : ℕ, p.2 = p.1 ++ [(m, 0)]) ∨
          (∃ m₁ m₂ : ℕ, p.2 = p.1 ++ [(m₁, 1), (m₂, 2)]) ∨
          (∃ m₁ m₂ : ℕ, p.2 = p.1 ++ [(m₁, 2), (m₂, 1)])} := rfl

@[simp, grind =]
theorem mem_treeTim_rel_one_iff {s t : List (ℕ × Fin 3)} :
    (s, t) ∈ treeTim.rel 1 ↔ ∃ m : ℕ, t = s ++ [(m, 1)] := Iff.rfl

@[simp, grind =]
theorem mem_treeTim_rel_two_iff {s t : List (ℕ × Fin 3)} :
    (s, t) ∈ treeTim.rel 2 ↔ ∃ m : ℕ, t = s ++ [(m, 2)] := Iff.rfl

@[simp, grind =]
theorem mem_treeTim_rel_zero_iff {s t : List (ℕ × Fin 3)} :
    (s, t) ∈ treeTim.rel 0 ↔
      (∃ m : ℕ, t = s ++ [(m, 0)]) ∨
        (∃ m₁ m₂ : ℕ, t = s ++ [(m₁, 1), (m₂, 2)]) ∨
        (∃ m₁ m₂ : ℕ, t = s ++ [(m₁, 2), (m₂, 1)]) := Iff.rfl

/-- Characterization of `(s, t) ∈ treeTim.rel 0` matching
$R' = \{t = s \cdot (m, 0)\} \cup (R'_1 \circ R'_2) \cup (R'_2 \circ R'_1)$. -/
theorem mem_treeTim_rel_zero_iff_comp {s t : List (ℕ × Fin 3)} :
    (s, t) ∈ treeTim.rel 0 ↔
      (∃ m : ℕ, t = s ++ [(m, 0)]) ∨
        (s, t) ∈ (treeTim.rel 1).comp (treeTim.rel 2) ∨
        (s, t) ∈ (treeTim.rel 2).comp (treeTim.rel 1) := by
  rw [mem_treeTim_rel_zero_iff]
  constructor
  · rintro (⟨m, rfl⟩ | ⟨m₁, m₂, rfl⟩ | ⟨m₁, m₂, rfl⟩)
    · exact Or.inl ⟨m, rfl⟩
    · exact Or.inr (Or.inl ⟨s ++ [(m₁, 1)], mem_treeTim_rel_one_iff.mpr ⟨m₁, rfl⟩,
        mem_treeTim_rel_two_iff.mpr ⟨m₂, (List.append_assoc s [(m₁, 1)] [(m₂, 2)]).symm⟩⟩)
    · exact Or.inr (Or.inr ⟨s ++ [(m₁, 2)], mem_treeTim_rel_two_iff.mpr ⟨m₁, rfl⟩,
        mem_treeTim_rel_one_iff.mpr ⟨m₂, (List.append_assoc s [(m₁, 2)] [(m₂, 1)]).symm⟩⟩)
  · rintro (⟨m, rfl⟩ | ⟨q, h1, h2⟩ | ⟨q, h2, h1⟩)
    · exact Or.inl ⟨m, rfl⟩
    · obtain ⟨m₁, h1eq⟩ := mem_treeTim_rel_one_iff.mp h1
      obtain ⟨m₂, h2eq⟩ := mem_treeTim_rel_two_iff.mp h2
      exact Or.inr (Or.inl ⟨m₁, m₂, by rw [h2eq, h1eq, List.append_assoc]; rfl⟩)
    · obtain ⟨m₁, h2eq⟩ := mem_treeTim_rel_two_iff.mp h2
      obtain ⟨m₂, h1eq⟩ := mem_treeTim_rel_one_iff.mp h1
      exact Or.inr (Or.inr ⟨m₁, m₂, by rw [h1eq, h2eq, List.append_assoc]; rfl⟩)

/-- Every relation of `treeTim` is serial. -/
theorem treeTim_serial (i : Fin 3) (s : List (ℕ × Fin 3)) :
    ∃ t : List (ℕ × Fin 3), (s, t) ∈ treeTim.rel i :=
  fin3_cases (P := fun j ↦ ∃ t : List (ℕ × Fin 3), (s, t) ∈ treeTim.rel j)
    ⟨s ++ [(0, 0)], mem_treeTim_rel_zero_iff.mpr (Or.inl ⟨0, rfl⟩)⟩
    ⟨s ++ [(0, 1)], mem_treeTim_rel_one_iff.mpr ⟨0, rfl⟩⟩
    ⟨s ++ [(0, 2)], mem_treeTim_rel_two_iff.mpr ⟨0, rfl⟩⟩ i

/-- `treeTim` satisfies the $(\mathrm{mix})$ frame condition $R_1 \circ R_2 \subseteq R_0$ and
$R_2 \circ R_1 \subseteq R_0$. -/
theorem treeTim_mix :
    (treeTim.rel 1).comp (treeTim.rel 2) ⊆ treeTim.rel 0 ∧
      (treeTim.rel 2).comp (treeTim.rel 1) ⊆ treeTim.rel 0 :=
  ⟨fun ⟨_, _⟩ h ↦ mem_treeTim_rel_zero_iff_comp.mpr (Or.inr (Or.inl h)),
   fun ⟨_, _⟩ h ↦ mem_treeTim_rel_zero_iff_comp.mpr (Or.inr (Or.inr h))⟩

private noncomputable def triSuccList (R : Fin 3 → SetRel W W) [Finite W] (i : Fin 3) (w : W) :
    List W := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  exact (Finset.univ.filter (fun v ↦ (w, v) ∈ R i)).toList

private lemma mem_triSuccList_iff {R : Fin 3 → SetRel W W} [Finite W] {i : Fin 3} {w v : W} :
    v ∈ triSuccList R i w ↔ (w, v) ∈ R i := by
  classical
  simp [triSuccList]

private lemma triSuccList_length_pos {R : Fin 3 → SetRel W W} [Finite W]
    (hser : ∀ i : Fin 3, ∀ u : W, ∃ v : W, (u, v) ∈ R i) (i : Fin 3) (w : W) :
    0 < (triSuccList R i w).length := by
  obtain ⟨v, hv⟩ := hser i w
  exact List.length_pos_of_mem (mem_triSuccList_iff.mpr hv)

private noncomputable def nextTriSucc {R : Fin 3 → SetRel W W} [Finite W]
    (hser : ∀ i : Fin 3, ∀ u : W, ∃ v : W, (u, v) ∈ R i) (i : Fin 3) (u : W) (n : ℕ) : W :=
  (triSuccList R i u)[n % (triSuccList R i u).length]'(Nat.mod_lt n
    (triSuccList_length_pos hser i u))

private lemma nextTriSucc_mem_rel {R : Fin 3 → SetRel W W} [Finite W]
    (hser : ∀ i : Fin 3, ∀ u : W, ∃ v : W, (u, v) ∈ R i) (i : Fin 3) (u : W) (n : ℕ) :
    (u, nextTriSucc hser i u n) ∈ R i :=
  mem_triSuccList_iff.mp (List.getElem_mem _)

private lemma exists_nat_nextTriSucc_eq {R : Fin 3 → SetRel W W} [Finite W]
    (hser : ∀ i : Fin 3, ∀ u : W, ∃ v : W, (u, v) ∈ R i) {i : Fin 3} {u v : W}
    (huv : (u, v) ∈ R i) :
    ∃ n : ℕ, nextTriSucc hser i u n = v := by
  obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp (mem_triSuccList_iff.mpr huv)
  refine ⟨k, ?_⟩
  simp only [nextTriSucc, Nat.mod_eq_of_lt hk]
  exact heq

private noncomputable def unfoldTri {R : Fin 3 → SetRel W W} [Finite W]
    (hser : ∀ i : Fin 3, ∀ u : W, ∃ v : W, (u, v) ∈ R i) (w : W)
    (s : List (ℕ × Fin 3)) : W :=
  s.foldl (fun u p ↦ nextTriSucc hser p.2 u p.1) w

private lemma unfoldTri_append_singleton {R : Fin 3 → SetRel W W} [Finite W]
    (hser : ∀ i : Fin 3, ∀ u : W, ∃ v : W, (u, v) ∈ R i) (w : W)
    (s : List (ℕ × Fin 3)) (m : ℕ) (i : Fin 3) :
    unfoldTri hser w (s ++ [(m, i)]) = nextTriSucc hser i (unfoldTri hser w s) m := by
  simp [unfoldTri]

private lemma isKripkeBoundedMorphism_unfoldTri_tim {F : KripkeFrame.{0, 0} (Fin 3)}
    [Finite F.World]
    (hser : ∀ i : Fin 3, ∀ u : F.World, ∃ v : F.World, (u, v) ∈ F.rel i)
    (hmix : (F.rel 1).comp (F.rel 2) ⊆ F.rel 0 ∧ (F.rel 2).comp (F.rel 1) ⊆ F.rel 0)
    (w : F.World) :
    IsKripkeBoundedMorphism (treeTim.rel : Fin 3 → SetRel (List (ℕ × Fin 3)) (List (ℕ × Fin 3)))
      F.rel (unfoldTri hser w) := by
  refine ⟨fun i (s t : List (ℕ × Fin 3)) hst ↦ ?_, fun i (s : List (ℕ × Fin 3)) v hsv ↦ ?_⟩
  · refine fin3_cases (P := fun j ↦ (s, t) ∈ treeTim.rel j →
        (unfoldTri hser w s, unfoldTri hser w t) ∈ F.rel j) ?_ ?_ ?_ i hst
    · intro h0
      rw [mem_treeTim_rel_zero_iff_comp] at h0
      rcases h0 with ⟨m, rfl⟩ | ⟨q, h1, h2⟩ | ⟨q, h2, h1⟩
      · rw [unfoldTri_append_singleton]
        exact nextTriSucc_mem_rel hser 0 _ m
      · obtain ⟨m₁, h1eq⟩ := mem_treeTim_rel_one_iff.mp h1
        obtain ⟨m₂, h2eq⟩ := mem_treeTim_rel_two_iff.mp h2
        rw [h2eq, h1eq]
        refine hmix.1 ⟨unfoldTri hser w (s ++ [(m₁, 1)]), ?_, ?_⟩
        · rw [unfoldTri_append_singleton]; exact nextTriSucc_mem_rel hser 1 _ m₁
        · rw [unfoldTri_append_singleton (s := s ++ [(m₁, 1)])]
          exact nextTriSucc_mem_rel hser 2 _ m₂
      · obtain ⟨m₁, h2eq⟩ := mem_treeTim_rel_two_iff.mp h2
        obtain ⟨m₂, h1eq⟩ := mem_treeTim_rel_one_iff.mp h1
        rw [h1eq, h2eq]
        refine hmix.2 ⟨unfoldTri hser w (s ++ [(m₁, 2)]), ?_, ?_⟩
        · rw [unfoldTri_append_singleton]; exact nextTriSucc_mem_rel hser 2 _ m₁
        · rw [unfoldTri_append_singleton (s := s ++ [(m₁, 2)])]
          exact nextTriSucc_mem_rel hser 1 _ m₂
    · intro h1
      rw [mem_treeTim_rel_one_iff] at h1
      rcases h1 with ⟨m, rfl⟩
      rw [unfoldTri_append_singleton]
      exact nextTriSucc_mem_rel hser 1 _ m
    · intro h2
      rw [mem_treeTim_rel_two_iff] at h2
      rcases h2 with ⟨m, rfl⟩
      rw [unfoldTri_append_singleton]
      exact nextTriSucc_mem_rel hser 2 _ m
  · obtain ⟨m, hm⟩ := exists_nat_nextTriSucc_eq hser hsv
    refine ⟨s ++ [(m, i)], ?_, ?_⟩
    · refine fin3_cases (P := fun j ↦ (s, s ++ [(m, j)]) ∈ treeTim.rel j)
        (mem_treeTim_rel_zero_iff.mpr (Or.inl ⟨m, rfl⟩))
        (mem_treeTim_rel_one_iff.mpr ⟨m, rfl⟩)
        (mem_treeTim_rel_two_iff.mpr ⟨m, rfl⟩) i
    · rw [unfoldTri_append_singleton, hm]

private lemma isKripkeBoundedMorphism_unfoldTri_tsc {F : KripkeFrame.{0, 0} (Fin 3)}
    [Finite F.World]
    (hrefl : ∀ i : Fin 3, ∀ u : F.World, (u, u) ∈ F.rel i)
    (hmix : (F.rel 1).comp (F.rel 2) ⊆ F.rel 0 ∧ (F.rel 2).comp (F.rel 1) ⊆ F.rel 0)
    (w : F.World) :
    IsKripkeBoundedMorphism (treeTsc.rel : Fin 3 → SetRel (List (ℕ × Fin 3)) (List (ℕ × Fin 3)))
      F.rel (unfoldTri (fun i u ↦ ⟨u, hrefl i u⟩) w) := by
  have hser : ∀ i : Fin 3, ∀ u : F.World, ∃ v : F.World, (u, v) ∈ F.rel i :=
    fun i u ↦ ⟨u, hrefl i u⟩
  have h1 : ∀ s t : List (ℕ × Fin 3), (s, t) ∈ treeTsc.rel 1 →
      (unfoldTri hser w s, unfoldTri hser w t) ∈ F.rel 1 := by
    intro s t ht
    rw [mem_treeTsc_rel_one_iff] at ht
    rcases ht with rfl | ⟨m, rfl⟩
    · exact hrefl 1 _
    · rw [unfoldTri_append_singleton]; exact nextTriSucc_mem_rel hser 1 _ m
  have h2 : ∀ s t : List (ℕ × Fin 3), (s, t) ∈ treeTsc.rel 2 →
      (unfoldTri hser w s, unfoldTri hser w t) ∈ F.rel 2 := by
    intro s t ht
    rw [mem_treeTsc_rel_two_iff] at ht
    rcases ht with rfl | ⟨m, rfl⟩
    · exact hrefl 2 _
    · rw [unfoldTri_append_singleton]; exact nextTriSucc_mem_rel hser 2 _ m
  refine ⟨fun i (s t : List (ℕ × Fin 3)) hst ↦ ?_, fun i (s : List (ℕ × Fin 3)) v hsv ↦ ?_⟩
  · refine fin3_cases (P := fun j ↦ (s, t) ∈ treeTsc.rel j →
        (unfoldTri hser w s, unfoldTri hser w t) ∈ F.rel j) ?_ (h1 s t) (h2 s t) i hst
    intro h0
    rw [mem_treeTsc_rel_zero_iff_comp] at h0
    rcases h0 with rfl | ⟨m, rfl⟩ | ⟨q, hq1, hq2⟩ | ⟨q, hq2, hq1⟩
    · exact hrefl 0 _
    · rw [unfoldTri_append_singleton]; exact nextTriSucc_mem_rel hser 0 _ m
    · exact hmix.1 ⟨unfoldTri hser w q, h1 s q hq1, h2 q t hq2⟩
    · exact hmix.2 ⟨unfoldTri hser w q, h2 s q hq2, h1 q t hq1⟩
  · obtain ⟨m, hm⟩ := exists_nat_nextTriSucc_eq hser hsv
    refine ⟨s ++ [(m, i)], ?_, ?_⟩
    · refine fin3_cases (P := fun j ↦ (s, s ++ [(m, j)]) ∈ treeTsc.rel j)
        (mem_treeTsc_rel_zero_iff.mpr (Or.inr (Or.inl ⟨m, rfl⟩)))
        (mem_treeTsc_rel_one_iff.mpr (Or.inr ⟨m, rfl⟩))
        (mem_treeTsc_rel_two_iff.mpr (Or.inr ⟨m, rfl⟩)) i
    · rw [unfoldTri_append_singleton, hm]

/-- Unfolding from a root `w` of a finite serial trimodal $(\mathrm{mix})$-frame `F` gives a
Kripke bounded morphism `treeTim → F` mapping `[]` to `w`. -/
theorem exists_kripkeBoundedMorphism_treeTim {F : KripkeFrame.{0, 0} (Fin 3)} [Finite F.World]
    (hser : ∀ i : Fin 3, ∀ u : F.World, ∃ v : F.World, (u, v) ∈ F.rel i)
    (hmix : (F.rel 1).comp (F.rel 2) ⊆ F.rel 0 ∧ (F.rel 2).comp (F.rel 1) ⊆ F.rel 0)
    (w : F.World) :
    ∃ f : List (ℕ × Fin 3) → F.World, f [] = w ∧
      IsKripkeBoundedMorphism (treeTim.rel : Fin 3 → SetRel (List (ℕ × Fin 3)) (List (ℕ × Fin 3)))
        F.rel f :=
  ⟨unfoldTri hser w, rfl, isKripkeBoundedMorphism_unfoldTri_tim hser hmix w⟩

/-- Unfolding from a root `w` of a finite reflexive trimodal $(\mathrm{mix})$-frame `F` gives a
Kripke bounded morphism `treeTsc → F` mapping `[]` to `w`. -/
theorem exists_kripkeBoundedMorphism_treeTsc {F : KripkeFrame.{0, 0} (Fin 3)} [Finite F.World]
    (hrefl : ∀ i : Fin 3, ∀ u : F.World, (u, u) ∈ F.rel i)
    (hmix : (F.rel 1).comp (F.rel 2) ⊆ F.rel 0 ∧ (F.rel 2).comp (F.rel 1) ⊆ F.rel 0)
    (w : F.World) :
    ∃ f : List (ℕ × Fin 3) → F.World, f [] = w ∧
      IsKripkeBoundedMorphism (treeTsc.rel : Fin 3 → SetRel (List (ℕ × Fin 3)) (List (ℕ × Fin 3)))
        F.rel f :=
  ⟨unfoldTri (fun i u ↦ ⟨u, hrefl i u⟩) w, rfl,
    isKripkeBoundedMorphism_unfoldTri_tsc hrefl hmix w⟩

/-- Soundness of $\mathsf{T}_3\mathsf{m}$ with respect to $T_{\omega, 3}^r$:
$\mathsf{T}_3\mathsf{m} \subseteq \mathrm{Log}(T_{\omega, 3}^r)$. -/
theorem logicT3m_subset_treeTsc_logic {P : Type v} :
    (logicT3m : Set (Formula (Fin 3) P)) ⊆ treeTsc.logic := by
  rw [logicT3m_def, logicAddSet_def]
  refine normalLogicClosure_minimal ?_ treeTsc.isNormalLogic_logic
  rintro φ (hφ | ⟨ψ, rfl⟩)
  · rw [logicFusion_def] at hφ
    refine normalLogicClosure_minimal (fun _ hmem ↦ ?_) treeTsc.isNormalLogic_logic hφ
    rcases Set.mem_iUnion.mp hmem with ⟨i, χ, hχ, rfl⟩
    rw [KripkeFrame.mem_logic_iff, Formula.kripkeValidOnFrame_mapModality_iff]
    have hT : (logicUniT : Set (Formula Unit P)) ⊆
        kripkeFrameLogic (fun _ : Unit ↦ treeTsc.rel i) := by
      rw [logicUniT_def]
      refine normalLogicClosure_minimal ?_
        (isNormalLogic_kripkeFrameLogic (fun _ : Unit ↦ treeTsc.rel i))
      rintro _ ⟨η, rfl⟩
      exact Formula.kripkeValidOnFrame_axiomT_of_refl
        (R := fun _ : Unit ↦ treeTsc.rel i) (i := ()) (treeTsc_refl i) η
    exact hT hχ
  · exact Formula.kripkeValidOnFrame_axiomMix_of_comp_subset treeTsc_mix.1 treeTsc_mix.2 ψ

/-- Soundness and completeness of $\mathsf{T}_3\mathsf{m}$ with respect to $T_{\omega, 3}^r$:
$\mathsf{T}_3\mathsf{m} = \mathrm{Log}(T_{\omega, 3}^r)$. -/
theorem logicT3m_eq_treeTsc_logic {P : Type v} :
    (logicT3m : Set (Formula (Fin 3) P)) = treeTsc.logic := by
  refine Set.Subset.antisymm logicT3m_subset_treeTsc_logic fun φ hφ ↦ ?_
  by_contra hnot
  obtain ⟨F, hfin, hrefl, hmix, _, hnotF⟩ := logicT3m_fmp hnot
  have : Finite F.World := hfin
  have hex : ∃ V : P → Set F.World, ∃ w : F.World, ¬ φ.KripkeSatisfies F.rel V w := by
    by_contra hall
    push Not at hall
    exact hnotF hall
  obtain ⟨V, w, hw⟩ := hex
  obtain ⟨f, hnil, hbm⟩ := exists_kripkeBoundedMorphism_treeTsc hrefl hmix w
  rw [← hnil, ← hbm.satisfies_iff V [] φ] at hw
  exact hw (hφ (fun p ↦ f ⁻¹' V p) [])

/-- Soundness of $\mathsf{D}_3\mathsf{m}$ with respect to $T_{\omega, 3}^i$:
$\mathsf{D}_3\mathsf{m} \subseteq \mathrm{Log}(T_{\omega, 3}^i)$. -/
theorem logicD3m_subset_treeTim_logic {P : Type v} :
    (logicD3m : Set (Formula (Fin 3) P)) ⊆ treeTim.logic := by
  rw [logicD3m_def, logicAddSet_def]
  refine normalLogicClosure_minimal ?_ treeTim.isNormalLogic_logic
  rintro φ (hφ | ⟨ψ, rfl⟩)
  · rw [logicFusion_def] at hφ
    refine normalLogicClosure_minimal (fun _ hmem ↦ ?_) treeTim.isNormalLogic_logic hφ
    rcases Set.mem_iUnion.mp hmem with ⟨i, χ, hχ, rfl⟩
    rw [KripkeFrame.mem_logic_iff, Formula.kripkeValidOnFrame_mapModality_iff]
    have hD : (logicUniD : Set (Formula Unit P)) ⊆
        kripkeFrameLogic (fun _ : Unit ↦ treeTim.rel i) := by
      rw [logicUniD_def]
      refine normalLogicClosure_minimal ?_
        (isNormalLogic_kripkeFrameLogic (fun _ : Unit ↦ treeTim.rel i))
      rintro _ ⟨η, rfl⟩
      exact Formula.kripkeValidOnFrame_axiomD_of_serial
        (R := fun _ : Unit ↦ treeTim.rel i) (i := ()) (treeTim_serial i) η
    exact hD hχ
  · exact Formula.kripkeValidOnFrame_axiomMix_of_comp_subset treeTim_mix.1 treeTim_mix.2 ψ

/-- Soundness and completeness of $\mathsf{D}_3\mathsf{m}$ with respect to $T_{\omega, 3}^i$:
$\mathsf{D}_3\mathsf{m} = \mathrm{Log}(T_{\omega, 3}^i)$. -/
theorem logicD3m_eq_treeTim_logic {P : Type v} :
    (logicD3m : Set (Formula (Fin 3) P)) = treeTim.logic := by
  refine Set.Subset.antisymm logicD3m_subset_treeTim_logic fun φ hφ ↦ ?_
  by_contra hnot
  obtain ⟨F, hfin, hser, hmix, _, hnotF⟩ := logicD3m_fmp hnot
  have : Finite F.World := hfin
  have hex : ∃ V : P → Set F.World, ∃ w : F.World, ¬ φ.KripkeSatisfies F.rel V w := by
    by_contra hall
    push Not at hall
    exact hnotF hall
  obtain ⟨V, w, hw⟩ := hex
  obtain ⟨f, hnil, hbm⟩ := exists_kripkeBoundedMorphism_treeTim hser hmix w
  rw [← hnil, ← hbm.satisfies_iff V [] φ] at hw
  exact hw (hφ (fun p ↦ f ⁻¹' V p) [])

end TrimodalTrees

end MultiModal

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiziano Dalmonte, Jim de Groot,
   "Intuitionistic Monotone Modal Logic: Proof Theory and Semantics", arXiv:2606.31870,
   https://arxiv.org/abs/2606.31870, DOI: https://doi.org/10.4204/EPTCS.447.16. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.UpperLower.Closure
public import Mathlib.Order.UpperLower.CompleteLattice
public import Papers.arxiv_2606_31870.AxiomInclusions

/-!
# Constructive Neighbourhood Semantics, Frame Correspondence, and System Separation

This module formalizes Section 2.2 of Dalmonte and de Groot (`arXiv:2606.31870`): upward closure
and upsets on preorders (reusing `Mathlib`'s `UpperSet` and `upperClosure`), constructive
neighbourhood frames and models, recursive forcing, persistence and uniform-substitution
invariance, frame validity, Lemma 2.4, continual frames,
soundness of $\mathsf{WM}$ and $\mathsf{IM} \oplus \mathrm{Ax}$, consistency, and concrete
multi-world countermodels separating $\mathsf{WM}$ from $\mathsf{IM}$ and pairwise separating all
14 canonical extensions in `canonical14Systems`.

## Main declarations

- `Papers.arxiv_2606_31870.upset`, `Papers.arxiv_2606_31870.isUpperSet_iff_upset_eq`:
  upward closure ${\uparrow}a$ via `upperClosure` and upset characterization.
- `Papers.arxiv_2606_31870.ConstructiveNbhFrame`,
  `Papers.arxiv_2606_31870.ConstructiveNbhModel`, `Papers.arxiv_2606_31870.Forces`,
  `Papers.arxiv_2606_31870.Forces.mono`: constructive neighbourhood frames, models, forcing,
  and persistence.
- `Papers.arxiv_2606_31870.FrameValidates`, `Papers.arxiv_2606_31870.FrameValidatesSet`,
  `Papers.arxiv_2606_31870.SemValidAx`,
  `Papers.arxiv_2606_31870.ConstructiveNbhFrame.IsContinual`,
  `Papers.arxiv_2606_31870.SatisfiesExtFrameConds`: frame validity, continual frames, and
  frame conditions for $\mathrm{Ax} \subseteq \{\mathsf{N}, \mathsf{P}, \mathsf{D}, \mathsf{T},
  \mathsf{K}\}$.
- `Papers.arxiv_2606_31870.wmProves_sound_frame`,
  `Papers.arxiv_2606_31870.frameValidates_axN`, `Papers.arxiv_2606_31870.frameValidates_axP`,
  `Papers.arxiv_2606_31870.frameValidates_axT`, `Papers.arxiv_2606_31870.frameValidates_axD`,
  `Papers.arxiv_2606_31870.frameValidates_axK`,
  `Papers.arxiv_2606_31870.frameValidates_axIDiam`,
  `Papers.arxiv_2606_31870.imExtProves_sound_of_frameConds`,
  `Papers.arxiv_2606_31870.imExtProves_sound`: Lemma 2.4 and soundness theorems.
- `Papers.arxiv_2606_31870.wmNotImFrame`, `Papers.arxiv_2606_31870.not_wmProves_axIDiam_bot`,
  `Papers.arxiv_2606_31870.not_wmProves_doubleNegDiamBot`,
  `Papers.arxiv_2606_31870.imExtProves_equiv_iff_eq_of_mem_canonical14Systems`: separation of
  $\mathsf{WM}$ from $\mathsf{IM}$ and pairwise inequivalence of the 14 canonical extensions.

## Source correspondence

- `calculus_IM_revision.tex` (Section 2.2): `upset`, `isUpperSet_iff_upset_eq`,
  `ConstructiveNbhFrame`, `ConstructiveNbhModel`, `Forces`, `Forces.mono`, `FrameValidates`,
  `FrameValidatesSet`, `SemValidAx`, `wmProves_sound_frame`, `frameValidates_axN`,
  `frameValidates_axP`, `frameValidates_axT`, `frameValidates_axD`, `frameValidates_axK`,
  `frameValidates_axIDiam`, `ConstructiveNbhFrame.IsContinual`, `SatisfiesExtFrameConds`,
  `imExtProves_sound_of_frameConds`, `imExtProves_sound`.
- `calculus_IM_revision.tex` (Section 2.1 diagram of 14 systems,
  Section 3.3 separation of $\mathsf{WM}$ and $\mathsf{IM}$): `wmNotImFrame`,
  `not_wmProves_axIDiam_bot`, `not_wmProves_doubleNegDiamBot`,
  `imExtProves_equiv_iff_eq_of_mem_canonical14Systems`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_31870

universe u v w

/-! ### Upward Closure and Upsets -/

section UpsetClosure

variable {W : Type w} [Preorder W]

/-- Upward closure ${\uparrow}a = \{y \in W \mid \exists x \in a,\, x \le y\}$ in a preorder,
defined as the underlying set of `Mathlib`'s `upperClosure a : UpperSet W`. -/
abbrev upset (a : Set W) : Set W := (upperClosure a : Set W)

/-- Definitional expansion of `upset`. -/
theorem upset_def (a : Set W) : upset a = (upperClosure a : Set W) := by rfl

@[grind =] theorem mem_upset {a : Set W} {y : W} :
    y ∈ upset a ↔ ∃ x ∈ a, x ≤ y := mem_upperClosure

/-- Every set is contained in its upward closure. -/
theorem subset_upset (a : Set W) : a ⊆ upset a := fun x hx ↦ mem_upset.mpr ⟨x, hx, le_rfl⟩

/-- The upward closure of any set is an upper set. -/
theorem isUpperSet_upset (a : Set W) : IsUpperSet (upset a) := (upperClosure a).upper

/-- A subset of a preorder is an upper set iff it equals its upward closure ${\uparrow}a = a$. -/
theorem isUpperSet_iff_upset_eq (a : Set W) : IsUpperSet a ↔ upset a = a :=
  upperClosure_eq.symm

end UpsetClosure

/-! ### Constructive Neighbourhood Frames, Models, and Forcing -/

section FramesAndModels

/-- Constructive neighbourhood frame $\mathfrak{F} = (W, \le, N)$ over a preorder `W`. -/
@[ext] structure ConstructiveNbhFrame (W : Type w) [Preorder W] where
  /-- Neighbourhood function assigning a collection of subsets of `W` to each world. -/
  neigh : W → Set (Set W)

/-- Constructive neighbourhood model $\mathfrak{M} = (\mathfrak{F}, V)$ with persistent valuation
`val : P → UpperSet W`. -/
@[ext] structure ConstructiveNbhModel (P : Type u) (W : Type w) [Preorder W] where
  /-- Underlying constructive neighbourhood frame. -/
  frame : ConstructiveNbhFrame W
  /-- Persistent valuation assigning an upset of `W` to each proposition letter. -/
  val : P → UpperSet W

/-- Constructive neighbourhood forcing $\mathfrak{M}, w \Vdash \varphi$ at world `w : W`. -/
def Forces {P : Type u} {W : Type w} [Preorder W] (M : ConstructiveNbhModel P W) :
    W → Formula P → Prop
  | w, .var p => w ∈ M.val p
  | _, .bot => False
  | w, .and φ ψ => Forces M w φ ∧ Forces M w ψ
  | w, .or φ ψ => Forces M w φ ∨ Forces M w ψ
  | w, .imp φ ψ => ∀ ⦃v : W⦄, w ≤ v → Forces M v φ → Forces M v ψ
  | w, .box φ => ∀ ⦃v : W⦄, w ≤ v → ∃ a ∈ M.frame.neigh v, ∀ u ∈ a, Forces M u φ
  | w, .diam φ => ∀ ⦃v : W⦄, w ≤ v → ∀ a ∈ M.frame.neigh v, ∃ u ∈ a, Forces M u φ

section ForcingAPI

variable {P : Type u} {Q : Type v} {W : Type w} [Preorder W] (M : ConstructiveNbhModel P W)

@[simp, grind =] theorem forces_var (w : W) (p : P) :
    Forces M w (.var p) ↔ w ∈ M.val p := by rfl
@[simp, grind =] theorem forces_bot (w : W) :
    Forces M w (.bot : Formula P) ↔ False := by rfl
@[simp, grind =] theorem forces_and (w : W) (φ ψ : Formula P) :
    Forces M w (φ.and ψ) ↔ Forces M w φ ∧ Forces M w ψ := by rfl
@[simp, grind =] theorem forces_or (w : W) (φ ψ : Formula P) :
    Forces M w (φ.or ψ) ↔ Forces M w φ ∨ Forces M w ψ := by rfl
@[simp, grind =] theorem forces_imp (w : W) (φ ψ : Formula P) :
    Forces M w (φ.imp ψ) ↔ ∀ ⦃v : W⦄, w ≤ v → Forces M v φ → Forces M v ψ := by rfl
@[simp, grind =] theorem forces_box (w : W) (φ : Formula P) :
    Forces M w φ.box ↔ ∀ ⦃v : W⦄, w ≤ v → ∃ a ∈ M.frame.neigh v, ∀ u ∈ a, Forces M u φ := by rfl
@[simp, grind =] theorem forces_diam (w : W) (φ : Formula P) :
    Forces M w φ.diam ↔ ∀ ⦃v : W⦄, w ≤ v → ∀ a ∈ M.frame.neigh v, ∃ u ∈ a, Forces M u φ := by rfl

@[simp, grind =] theorem forces_neg (w : W) (φ : Formula P) :
    Forces M w φ.neg ↔ ∀ ⦃v : W⦄, w ≤ v → ¬ Forces M v φ := by
  rw [Formula.neg_def, forces_imp]; simp

@[simp, grind =] theorem forces_top (w : W) : Forces M w (.top : Formula P) ↔ True := by
  rw [Formula.top_def, forces_neg]; simp

@[simp, grind =] theorem forces_biimp (w : W) (φ ψ : Formula P) :
    Forces M w (φ.biimp ψ) ↔ ∀ ⦃v : W⦄, w ≤ v → (Forces M v φ ↔ Forces M v ψ) := by
  rw [Formula.biimp_def, forces_and, forces_imp, forces_imp]
  exact ⟨fun ⟨h₁, h₂⟩ _ hv ↦ ⟨h₁ hv, h₂ hv⟩, fun h ↦ ⟨fun _ hv ↦ (h hv).mp, fun _ hv ↦ (h hv).mpr⟩⟩

@[simp, grind =] theorem forces_bigAnd (w : W) :
    ∀ l : List (Formula P), Forces M w (Formula.bigAnd l) ↔ ∀ φ ∈ l, Forces M w φ
  | [] => by simp
  | φ :: l => by simp [forces_bigAnd w l]

@[simp, grind =] theorem forces_multisetBigAnd (w : W) (m : Multiset (Formula P)) :
    Forces M w (Formula.multisetBigAnd m) ↔ ∀ φ ∈ m, Forces M w φ := by
  rw [Formula.multisetBigAnd_def, forces_bigAnd]
  simp

/-- Persistence (heredity) of forcing along the preorder on `W`. -/
theorem Forces.mono {M : ConstructiveNbhModel P W} {w v : W} {φ : Formula P}
    (hwv : w ≤ v) (h : Forces M w φ) : Forces M v φ := by
  induction φ generalizing w v with
  | var p => exact (M.val p).upper hwv h
  | bot => exact h.elim
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ hwv h.1, ih₂ hwv h.2⟩
  | or _ _ ih₁ ih₂ => exact h.imp (ih₁ hwv) (ih₂ hwv)
  | imp _ _ _ _ | box _ _ | diam _ _ => exact fun _ hvu ↦ h (hwv.trans hvu)

/-- Pullback persistent valuation induced by a substitution `σ : P → Formula Q`. -/
def substVal (M : ConstructiveNbhModel Q W) (σ : P → Formula Q) (p : P) : UpperSet W :=
  ⟨{w : W | Forces M w (σ p)}, fun _ _ hwu hw ↦ hw.mono hwu⟩

/-- Definitional expansion of `substVal`. -/
theorem substVal_def (M : ConstructiveNbhModel Q W) (σ : P → Formula Q) (p : P) :
    substVal M σ p = ⟨{w : W | Forces M w (σ p)}, fun _ _ hwu hw ↦ hw.mono hwu⟩ := by rfl

@[simp, grind =] theorem mem_substVal_iff (M : ConstructiveNbhModel Q W) (σ : P → Formula Q)
    (p : P) (w : W) : w ∈ substVal M σ p ↔ Forces M w (σ p) := by
  rw [substVal_def]; rfl

/-- Substitution lemma for constructive neighbourhood forcing. -/
@[simp, grind =] theorem forces_subst (M : ConstructiveNbhModel Q W) (σ : P → Formula Q) (w : W)
    (φ : Formula P) : Forces M w (φ.subst σ) ↔ Forces ⟨M.frame, substVal M σ⟩ w φ := by
  induction φ generalizing w with
  | var _ => simp
  | bot => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁ w, ih₂ w]
  | imp _ _ ih₁ ih₂ =>
    simp only [Formula.subst_imp, forces_imp]
    exact forall_congr' fun v ↦ imp_congr_right fun _ ↦ imp_congr (ih₁ v) (ih₂ v)
  | box _ ih =>
    simp only [Formula.subst_box, forces_box]
    exact forall_congr' fun v ↦ imp_congr_right fun _ ↦ exists_congr fun a ↦
      and_congr_right fun _ ↦ forall_congr' fun u ↦ imp_congr_right fun _ ↦ ih u
  | diam _ ih =>
    simp only [Formula.subst_diam, forces_diam]
    exact forall_congr' fun v ↦ imp_congr_right fun _ ↦ forall_congr' fun a ↦
      imp_congr_right fun _ ↦ exists_congr fun u ↦ and_congr_right fun _ ↦ ih u

end ForcingAPI

/-! ### Frame Validity, Continual Frames, and Frame Conditions -/

section Validity

/-- Frame validity $\mathfrak{F} \Vdash \varphi$: `φ` is forced everywhere under all valuations. -/
def FrameValidates {P : Type u} {W : Type w} [Preorder W] (F : ConstructiveNbhFrame W)
    (φ : Formula P) : Prop := ∀ (val : P → UpperSet W) (w : W), Forces ⟨F, val⟩ w φ

/-- Definitional expansion of `FrameValidates`. -/
theorem frameValidates_def {P : Type u} {W : Type w} [Preorder W] (F : ConstructiveNbhFrame W)
    (φ : Formula P) :
    FrameValidates F φ = ∀ (val : P → UpperSet W) (w : W), Forces ⟨F, val⟩ w φ := by rfl

@[simp, grind =] theorem frameValidates_iff {P : Type u} {W : Type w} [Preorder W]
    (F : ConstructiveNbhFrame W) (φ : Formula P) :
    FrameValidates F φ ↔ ∀ (val : P → UpperSet W) (w : W), Forces ⟨F, val⟩ w φ := by rfl

/-- Frame validity for a set of formulas $\mathfrak{F} \Vdash \Phi$. -/
def FrameValidatesSet {P : Type u} {W : Type w} [Preorder W] (F : ConstructiveNbhFrame W)
    (Φ : Set (Formula P)) : Prop := ∀ φ ∈ Φ, FrameValidates F φ

/-- Definitional expansion of `FrameValidatesSet`. -/
theorem frameValidatesSet_def {P : Type u} {W : Type w} [Preorder W] (F : ConstructiveNbhFrame W)
    (Φ : Set (Formula P)) : FrameValidatesSet F Φ = ∀ φ ∈ Φ, FrameValidates F φ := by rfl

@[simp, grind =] theorem frameValidatesSet_iff {P : Type u} {W : Type w} [Preorder W]
    (F : ConstructiveNbhFrame W) (Φ : Set (Formula P)) :
    FrameValidatesSet F Φ ↔ ∀ φ ∈ Φ, FrameValidates F φ := by rfl

/-- Semantic consequence $\Vdash_{\mathrm{Ax}} \varphi$ over constructive neighbourhood frames. -/
def SemValidAx {P : Type u} (Ax : Set (Formula P)) (φ : Formula P) : Prop :=
  ∀ (W : Type u) [Preorder W] (F : ConstructiveNbhFrame W),
    FrameValidatesSet F Ax → FrameValidates F φ

/-- Definitional expansion of `SemValidAx`. -/
theorem semValidAx_def {P : Type u} (Ax : Set (Formula P)) (φ : Formula P) :
    SemValidAx Ax φ = ∀ (W : Type u) [Preorder W] (F : ConstructiveNbhFrame W),
      FrameValidatesSet F Ax → FrameValidates F φ := by rfl

@[simp, grind =] theorem semValidAx_iff {P : Type u} (Ax : Set (Formula P)) (φ : Formula P) :
    SemValidAx Ax φ ↔ ∀ (W : Type u) [Preorder W] (F : ConstructiveNbhFrame W),
      FrameValidatesSet F Ax → FrameValidates F φ := by rfl

/-- Continual frame property: `(F.neigh w).Nonempty` persists upward to
every `v ≥ w`. -/
def ConstructiveNbhFrame.IsContinual {W : Type w} [Preorder W]
    (F : ConstructiveNbhFrame W) : Prop :=
  ∀ ⦃w v : W⦄, (F.neigh w).Nonempty → w ≤ v → (F.neigh v).Nonempty

/-- Definitional expansion of `ConstructiveNbhFrame.IsContinual`. -/
theorem isContinual_def {W : Type w} [Preorder W] (F : ConstructiveNbhFrame W) :
    F.IsContinual = ∀ ⦃w v : W⦄, (F.neigh w).Nonempty → w ≤ v → (F.neigh v).Nonempty := by rfl

@[simp, grind =] theorem isContinual_iff {W : Type w} [Preorder W] (F : ConstructiveNbhFrame W) :
    F.IsContinual ↔ ∀ ⦃w v : W⦄, (F.neigh w).Nonempty → w ≤ v → (F.neigh v).Nonempty := by rfl

/-- Frame conditions associated with an extension axiom set `Ax : Set ExtAxiom`. -/
structure SatisfiesExtFrameConds (Ax : Set ExtAxiom) {W : Type w} [Preorder W]
    (F : ConstructiveNbhFrame W) : Prop where
  /-- The frame is continual. -/
  continual : F.IsContinual
  /-- Condition for $\mathsf{N}$: every world has at least one neighbourhood. -/
  nonempty_of_N : .N ∈ Ax → ∀ w, (F.neigh w).Nonempty
  /-- Condition for $\mathsf{P}$: no world has the empty set as a neighbourhood. -/
  not_empty_mem_of_P : .P ∈ Ax → ∀ w, ∅ ∉ F.neigh w
  /-- Condition for $\mathsf{T}$: every neighbourhood of `w` contains `w`. -/
  mem_of_T : .T ∈ Ax → ∀ w, ∀ U ∈ F.neigh w, w ∈ U
  /-- Condition for $\mathsf{D}$: any two neighbourhoods of `w` have nonempty intersection. -/
  inter_nonempty_of_D : .D ∈ Ax → ∀ w, ∀ U₁ ∈ F.neigh w, ∀ U₂ ∈ F.neigh w, (U₁ ∩ U₂).Nonempty
  /-- Condition for $\mathsf{K}$: `F.neigh w` is closed under binary intersections. -/
  inter_mem_of_K : .K ∈ Ax → ∀ w, ∀ U₁ ∈ F.neigh w, ∀ U₂ ∈ F.neigh w, U₁ ∩ U₂ ∈ F.neigh w

/-- Monotonicity of `SatisfiesExtFrameConds` under subset of extension axiom sets. -/
theorem SatisfiesExtFrameConds.anti {A₁ A₂ : Set ExtAxiom} {W : Type w} [Preorder W]
    {F : ConstructiveNbhFrame W} (hsub : A₁ ⊆ A₂) (hF : SatisfiesExtFrameConds A₂ F) :
    SatisfiesExtFrameConds A₁ F where
  continual := hF.continual
  nonempty_of_N h := hF.nonempty_of_N (hsub h)
  not_empty_mem_of_P h := hF.not_empty_mem_of_P (hsub h)
  mem_of_T h := hF.mem_of_T (hsub h)
  inter_nonempty_of_D h := hF.inter_nonempty_of_D (hsub h)
  inter_mem_of_K h := hF.inter_mem_of_K (hsub h)

/-- Frame validity is preserved under uniform substitution. -/
theorem FrameValidates.subst {P : Type u} {Q : Type v} {W : Type w} [Preorder W]
    {F : ConstructiveNbhFrame W} {φ : Formula P} (h : FrameValidates F φ)
    (σ : P → Formula Q) : FrameValidates F (φ.subst σ) := fun val w ↦
  (forces_subst ⟨F, val⟩ σ w φ).mpr (h (substVal ⟨F, val⟩ σ) w)

end Validity

/-! ### Lemma 2.4 (Frame Conditions) and Soundness -/

section Soundness

variable {P : Type u} {W : Type w} [Preorder W] {F : ConstructiveNbhFrame W}

/-- Every constructive neighbourhood frame validates `axMnc`. -/
theorem frameValidates_axMnc (F : ConstructiveNbhFrame W) (φ : Formula P) :
    FrameValidates F (axMnc φ) := fun val w ↦ by
  rw [axMnc_def, forces_imp]; intro v _ hv
  rcases (forces_and ⟨F, val⟩ v _ _).mp hv with ⟨hvBox, hvNegDiam⟩
  obtain ⟨a, ha, hφ⟩ := hvBox le_rfl; obtain ⟨u, hu, huNeg⟩ := hvNegDiam le_rfl a ha
  exact (forces_neg ⟨F, val⟩ u φ).mp huNeg le_rfl (hφ u hu)

/-- Soundness of `HilbertProv E` on any constructive neighbourhood frame validating `E`. -/
theorem hilbertProv_sound_frame {E : Set (Formula P)} {φ : Formula P}
    (hE : FrameValidatesSet F E) (h : HilbertProv E φ) : FrameValidates F φ := by
  induction h with
  | axK_ipl => exact fun _ _ _ _ hvφ _ hvu _ ↦ hvφ.mono hvu
  | axS_ipl =>
    exact fun _ _ _ _ hv₁ _ hvu hu₂ _ hut htφ ↦ hv₁ (hvu.trans hut) htφ le_rfl (hu₂ hut htφ)
  | axAndIntro => exact fun _ _ _ _ hvφ _ hvu huψ ↦ ⟨hvφ.mono hvu, huψ⟩
  | axAndElimL => exact fun _ _ _ _ h ↦ h.1
  | axAndElimR => exact fun _ _ _ _ h ↦ h.2
  | axOrIntroL => exact fun _ _ _ _ h ↦ Or.inl h
  | axOrIntroR => exact fun _ _ _ _ h ↦ Or.inr h
  | axOrElim =>
    exact fun _ _ _ _ hv₁ _ hvu hu₂ _ hut hOr ↦ hOr.elim (hv₁ (hvu.trans hut)) (hu₂ hut)
  | axEfq => exact fun _ _ _ _ hbot ↦ False.elim hbot
  | ax hχ => exact hE _ hχ
  | mp _ _ ih₁ ih₂ => exact fun val w ↦ ih₁ val w le_rfl (ih₂ val w)
  | subst _ σ ih => exact ih.subst σ
  | monBox _ ih =>
    intro val _ v _ hvBox u hvu; obtain ⟨a, ha, hφ⟩ := hvBox hvu
    exact ⟨a, ha, fun t ht ↦ ih val t le_rfl (hφ t ht)⟩
  | monDiam _ ih =>
    intro val _ v _ hvDiam u hvu a ha; obtain ⟨t, ht, htφ⟩ := hvDiam hvu a ha
    exact ⟨t, ht, ih val t le_rfl htφ⟩

/-- Every theorem of $\mathsf{WM}$ is valid on every constructive neighbourhood frame. -/
theorem wmProves_sound_frame {φ : Formula P} (h : WMProves φ) : FrameValidates F φ :=
  hilbertProv_sound_frame (fun _ hχ ↦ by
    rw [wmAxioms_def] at hχ; rcases hχ with ⟨ψ, rfl⟩; exact frameValidates_axMnc F ψ)
    ((wmProves_def φ).mp h)

/-- Lemma 2.4(1): `(∀ w, (F.neigh w).Nonempty)` implies frame validity of `axN`. -/
theorem frameValidates_axN (hN : ∀ w : W, (F.neigh w).Nonempty) :
    FrameValidates F (axN : Formula P) := fun val w ↦ by
  rw [axN_def, forces_box]; intro v _; obtain ⟨a, ha⟩ := hN v
  exact ⟨a, ha, fun u _ ↦ (forces_top ⟨F, val⟩ u).mpr trivial⟩

/-- Lemma 2.4(2): `(∀ w, ∅ ∉ F.neigh w)` implies frame validity of `axP`. -/
theorem frameValidates_axP (hP : ∀ w : W, ∅ ∉ F.neigh w) :
    FrameValidates F (axP : Formula P) := fun val w ↦ by
  rw [axP_def, forces_diam]; intro v _ a ha
  obtain ⟨u, hu⟩ := Set.nonempty_iff_ne_empty.mpr fun hemp ↦ hP v (hemp ▸ ha)
  exact ⟨u, hu, (forces_top ⟨F, val⟩ u).mpr trivial⟩

/-- Lemma 2.4(3): `(∀ w U, U ∈ F.neigh w → w ∈ U)` implies frame validity of `axT`. -/
theorem frameValidates_axT (hT : ∀ w : W, ∀ U ∈ F.neigh w, w ∈ U) (φ : Formula P) :
    FrameValidates F (axT φ) := fun val w ↦ by
  rw [axT_def, axTBox_def, axTDiam_def, forces_and]
  refine ⟨fun v _ hvBox ↦ ?_, fun v _ hvφ u hvu U hU ↦ ⟨u, hT u U hU, hvφ.mono hvu⟩⟩
  obtain ⟨U, hU, hφ⟩ := hvBox le_rfl; exact hφ v (hT v U hU)

/-- Lemma 2.4(4): binary intersection nonemptiness implies frame validity of `axD`. -/
theorem frameValidates_axD
    (hD : ∀ w : W, ∀ U₁ ∈ F.neigh w, ∀ U₂ ∈ F.neigh w, (U₁ ∩ U₂).Nonempty) (φ : Formula P) :
    FrameValidates F (axD φ) := fun val w ↦ by
  rw [axD_def, forces_imp]; intro v _ hvBox u hvu U₂ hU₂
  obtain ⟨U₁, hU₁, hφ⟩ := hvBox hvu; obtain ⟨t, ht₁, ht₂⟩ := hD u U₁ hU₁ U₂ hU₂
  exact ⟨t, ht₂, hφ t ht₁⟩

/-- Lemma 2.4(5): binary intersection closure implies frame validity of `axK`. -/
theorem frameValidates_axK
    (hK : ∀ w : W, ∀ U₁ ∈ F.neigh w, ∀ U₂ ∈ F.neigh w, U₁ ∩ U₂ ∈ F.neigh w) (φ ψ : Formula P) :
    FrameValidates F (axK φ ψ) := fun val w ↦ by
  rw [axK_def, axKBox_def, axKDiam_def, forces_and]
  refine ⟨fun v _ hvImp u hvu huBox t hut ↦ ?_, fun v _ hvImp u hvu huDiam t hut U₂ hU₂ ↦ ?_⟩
  · obtain ⟨U₁, hU₁, hImp⟩ := hvImp (hvu.trans hut); obtain ⟨U₂, hU₂, hφ⟩ := huBox hut
    exact ⟨U₁ ∩ U₂, hK t U₁ hU₁ U₂ hU₂, fun s ⟨hs₁, hs₂⟩ ↦ hImp s hs₁ le_rfl (hφ s hs₂)⟩
  · obtain ⟨U₁, hU₁, hImp⟩ := hvImp (hvu.trans hut)
    obtain ⟨s, ⟨hs₁, hs₂⟩, hsφ⟩ := huDiam hut (U₁ ∩ U₂) (hK t U₁ hU₁ U₂ hU₂)
    exact ⟨s, hs₂, hImp s hs₁ le_rfl hsφ⟩

/-- Lemma 2.4(6): `F.IsContinual` implies frame validity of `axIDiam`. -/
theorem frameValidates_axIDiam (hCont : F.IsContinual) (φ : Formula P) :
    FrameValidates F (axIDiam φ) := fun val w ↦ by
  rw [axIDiam_def, forces_imp]; intro v _ hvImp u hvu U hU
  have huBox : Forces ⟨F, val⟩ u Formula.top.box := fun t hut ↦ by
    obtain ⟨a, ha⟩ := hCont ⟨U, hU⟩ hut
    exact ⟨a, ha, fun s _ ↦ (forces_top ⟨F, val⟩ s).mpr trivial⟩
  exact hvImp hvu huBox le_rfl U hU

/-- Every frame satisfying `SatisfiesExtFrameConds Ax F` validates `imExtAxioms Ax`. -/
theorem SatisfiesExtFrameConds.frameValidatesSet_imExtAxioms {Ax : Set ExtAxiom}
    (hF : SatisfiesExtFrameConds Ax F) :
    FrameValidatesSet F (imExtAxioms Ax : Set (Formula P)) := by
  intro χ hχ
  rw [imExtAxioms_def, imAxioms_def, wmAxioms_def] at hχ
  simp only [Set.mem_union, Set.mem_ofPred_eq] at hχ
  rcases hχ with (⟨ψ, rfl⟩ | ⟨ψ, rfl⟩) | hAx
  · exact frameValidates_axMnc F ψ
  · exact frameValidates_axIDiam hF.continual ψ
  · rcases mem_extAxiomSet_iff.mp hAx with ⟨a, ha, hm⟩
    cases a with
    | N => rw [extAxiomInstances_N, Set.mem_singleton_iff] at hm; subst hm
           exact frameValidates_axN (hF.nonempty_of_N ha)
    | P => rw [extAxiomInstances_P, Set.mem_singleton_iff] at hm; subst hm
           exact frameValidates_axP (hF.not_empty_mem_of_P ha)
    | D => rw [extAxiomInstances_D] at hm; rcases hm with ⟨ψ, rfl⟩
           exact frameValidates_axD (hF.inter_nonempty_of_D ha) ψ
    | T => rw [extAxiomInstances_T] at hm; rcases hm with ⟨ψ, rfl⟩
           exact frameValidates_axT (hF.mem_of_T ha) ψ
    | K => rw [extAxiomInstances_K] at hm; rcases hm with ⟨φ, ψ, rfl⟩
           exact frameValidates_axK (hF.inter_mem_of_K ha) φ ψ

/-- Soundness of $\mathsf{IM} \oplus \mathrm{Ax}$ under `SatisfiesExtFrameConds Ax F`. -/
theorem imExtProves_sound_of_frameConds {Ax : Set ExtAxiom} (hF : SatisfiesExtFrameConds Ax F)
    {φ : Formula P} (h : IMExtProves Ax φ) : FrameValidates F φ :=
  hilbertProv_sound_frame hF.frameValidatesSet_imExtAxioms ((imExtProves_def Ax φ).mp h)

/-- Soundness of $\mathsf{IM} \oplus \mathrm{Ax}$ on any frame validating `imExtAxioms Ax`. -/
theorem imExtProves_sound_frame {Ax : Set ExtAxiom}
    (hF : FrameValidatesSet F (imExtAxioms Ax : Set (Formula P))) {φ : Formula P}
    (h : IMExtProves Ax φ) : FrameValidates F φ :=
  hilbertProv_sound_frame hF ((imExtProves_def Ax φ).mp h)

/-- Soundness of $\mathsf{IM} \oplus \mathrm{Ax}$ with respect to `SemValidAx`. -/
theorem imExtProves_sound {Ax : Set ExtAxiom} {φ : Formula P} (h : IMExtProves Ax φ) :
    SemValidAx (imExtAxioms Ax : Set (Formula P)) φ := fun _ _ _ hF ↦ imExtProves_sound_frame hF h

end Soundness

end FramesAndModels

/-! ### Concrete Frames, Consistency, and Separation of $\mathsf{WM}$, $\mathsf{IM}$, and the 14
Canonical Extensions -/

section Separation

variable {P : Type u}

/-- Concrete one-point constructive neighbourhood frame on `Unit` with `neigh () = {Set.univ}`. -/
def unitNbhFrame : ConstructiveNbhFrame Unit where
  neigh _ := {Set.univ}

/-- Definitional expansion of `unitNbhFrame`. -/
theorem unitNbhFrame_def : unitNbhFrame = ⟨fun _ ↦ {Set.univ}⟩ := by rfl

@[simp, grind =] theorem unitNbhFrame_neigh (u : Unit) :
    unitNbhFrame.neigh u = {Set.univ} := by rfl

/-- Concrete one-point constructive neighbourhood model over `unitNbhFrame`. -/
def unitNbhModel (P : Type u) : ConstructiveNbhModel P Unit := ⟨unitNbhFrame, fun _ ↦ ⊥⟩

/-- Definitional expansion of `unitNbhModel`. -/
theorem unitNbhModel_def (P : Type u) : unitNbhModel P = ⟨unitNbhFrame, fun _ ↦ ⊥⟩ := by rfl

@[simp, grind =] theorem unitNbhModel_frame : (unitNbhModel P).frame = unitNbhFrame := by rfl
@[simp, grind =] theorem unitNbhModel_val (p : P) : (unitNbhModel P).val p = ⊥ := by rfl

/-- The one-point frame `unitNbhFrame` satisfies `SatisfiesExtFrameConds Ax` for every `Ax`. -/
theorem unitNbhFrame_satisfiesExtFrameConds (Ax : Set ExtAxiom) :
    SatisfiesExtFrameConds Ax unitNbhFrame where
  continual _ _ _ _ := ⟨Set.univ, rfl⟩
  nonempty_of_N _ _ := ⟨Set.univ, rfl⟩
  not_empty_mem_of_P _ _ h :=
    (Set.mem_singleton_iff.mp h ▸ Set.mem_univ () : () ∈ (∅ : Set Unit))
  mem_of_T _ w _ hU := Set.mem_singleton_iff.mp hU ▸ Set.mem_univ w
  inter_nonempty_of_D _ _ _ h₁ _ h₂ :=
    ⟨(), Set.mem_singleton_iff.mp h₁ ▸ Set.mem_univ (),
      Set.mem_singleton_iff.mp h₂ ▸ Set.mem_univ ()⟩
  inter_mem_of_K _ _ _ h₁ _ h₂ := by
    rw [Set.mem_singleton_iff.mp h₁, Set.mem_singleton_iff.mp h₂, Set.inter_self]; rfl

/-- Consistency of $\mathsf{IM} \oplus \mathrm{Ax}$ for every extension axiom set `Ax`. -/
theorem not_imExtProves_bot (Ax : Set ExtAxiom) : ¬ IMExtProves Ax (.bot : Formula P) := fun h ↦
  imExtProves_sound_of_frameConds (unitNbhFrame_satisfiesExtFrameConds Ax) h (unitNbhModel P).val ()

/-- Consistency of $\mathsf{IM}$. -/
theorem not_imProves_bot : ¬ IMProves (.bot : Formula P) := fun h ↦
  not_imExtProves_bot ∅ ((imExtProves_empty_iff (.bot : Formula P)).mpr h)

/-- Consistency of $\mathsf{WM}$. -/
theorem not_wmProves_bot : ¬ WMProves (.bot : Formula P) := fun h ↦
  not_imProves_bot ((imProves_def _).mpr
    (HilbertProv.mono wmAxioms_subset_imAxioms ((wmProves_def _).mp h)))

/-- Two-world non-continual constructive neighbourhood frame on `Bool` (`false ≤ true`) with
`neigh false = {Set.univ}` and `neigh true = ∅`, separating $\mathsf{WM}$ from $\mathsf{IM}$. -/
def wmNotImFrame : ConstructiveNbhFrame Bool where
  neigh b := if b then ∅ else {Set.univ}

/-- Definitional expansion of `wmNotImFrame`. -/
theorem wmNotImFrame_def : wmNotImFrame = ⟨fun b ↦ if b then ∅ else {Set.univ}⟩ := by rfl

@[simp] theorem wmNotImFrame_neigh_false : wmNotImFrame.neigh false = {Set.univ} := by
  rw [wmNotImFrame_def]; simp

@[simp] theorem wmNotImFrame_neigh_true : wmNotImFrame.neigh true = ∅ := by
  rw [wmNotImFrame_def]; simp

/-- `wmNotImFrame` is not continual. -/
theorem not_isContinual_wmNotImFrame : ¬ wmNotImFrame.IsContinual := by
  intro hCont
  have hne : (wmNotImFrame.neigh true).Nonempty :=
    hCont ⟨Set.univ, by simp⟩ (Bool.false_le true)
  simp at hne

/-- The $\mathsf{IM}$-axiom instance `axIDiam .bot` is not derivable in $\mathsf{WM}$. -/
theorem not_wmProves_axIDiam_bot : ¬ WMProves (axIDiam (.bot : Formula P)) := by
  intro hprov
  let M : ConstructiveNbhModel P Bool := ⟨wmNotImFrame, fun _ ↦ ⊥⟩
  have hval := wmProves_sound_frame (F := wmNotImFrame) hprov M.val false
  rw [axIDiam_def, forces_imp] at hval
  have hPrem : Forces M false (Formula.top.box.imp Formula.bot.diam) := by
    rw [forces_imp]
    intro v _ hvBox
    rw [forces_box] at hvBox
    obtain ⟨a, ha, _⟩ := hvBox (Bool.le_true v)
    simp [M] at ha
  have hDiam := hval le_rfl hPrem
  rw [forces_diam] at hDiam
  obtain ⟨u, _, hubot⟩ := hDiam le_rfl Set.univ (by simp)
  exact hubot

/-- The $\Box$-free theorem `((◇⊥ → ⊥) → ⊥) → ◇⊥` of $\mathsf{IM}$ is not derivable in
$\mathsf{WM}$ (Section 3.3). -/
theorem not_wmProves_doubleNegDiamBot :
    ¬ WMProves (((Formula.bot.diam.imp .bot).imp .bot).imp Formula.bot.diam : Formula P) := by
  intro hprov
  let M : ConstructiveNbhModel P Bool := ⟨wmNotImFrame, fun _ ↦ ⊥⟩
  have hval := wmProves_sound_frame (F := wmNotImFrame) hprov M.val false
  have hTrueDiam : Forces M true Formula.bot.diam := by
    rw [forces_diam]
    intro v hv a ha
    have hv_eq : v = true := le_antisymm (Bool.le_true v) hv
    subst hv_eq
    simp [M] at ha
  have hPrem : Forces M false ((Formula.bot.diam.imp .bot).imp .bot) := by
    rw [forces_imp]
    intro v _ hvNeg
    rw [forces_imp] at hvNeg
    exact hvNeg (v := true) (Bool.le_true v) hTrueDiam
  rw [forces_imp] at hval
  have hDiam := hval le_rfl hPrem
  rw [forces_diam] at hDiam
  obtain ⟨u, _, hubot⟩ := hDiam le_rfl Set.univ (by simp)
  exact hubot

private inductive DiscTwo where | w0 | w1 deriving DecidableEq

private instance DiscTwo.instPreorder : Preorder DiscTwo where
  le := Eq
  le_refl _ := rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂

@[simp] private lemma DiscTwo.le_iff {x y : DiscTwo} : (x ≤ y) ↔ x = y := Iff.rfl

private inductive DiscThree where | w0 | w1 | w2 deriving DecidableEq

private instance DiscThree.instPreorder : Preorder DiscThree where
  le := Eq
  le_refl _ := rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂

@[simp] private lemma DiscThree.le_iff {x y : DiscThree} : (x ≤ y) ↔ x = y := Iff.rfl

private theorem not_imExtProves_axN :
    ¬ IMExtProves ({.P, .D, .T, .K} : Set ExtAxiom) (axN : Formula P) := by
  intro hprov
  let F : ConstructiveNbhFrame Unit := ⟨fun _ ↦ ∅⟩
  have hF : SatisfiesExtFrameConds ({.P, .D, .T, .K} : Set ExtAxiom) F :=
    { continual := fun _ _ ⟨_, ha⟩ _ ↦ False.elim ha
      nonempty_of_N := fun h ↦ by simp at h
      not_empty_mem_of_P := fun _ _ h ↦ h
      mem_of_T := fun _ _ _ h ↦ h.elim
      inter_nonempty_of_D := fun _ _ _ h ↦ h.elim
      inter_mem_of_K := fun _ _ _ h ↦ h.elim }
  have hval := imExtProves_sound_of_frameConds hF hprov (fun _ ↦ ⊥) ()
  rw [axN_def, forces_box] at hval
  obtain ⟨a, ha, _⟩ := hval le_rfl
  exact ha

private theorem not_imExtProves_axP :
    ¬ IMExtProves ({.N, .K} : Set ExtAxiom) (axP : Formula P) := by
  intro hprov
  let F : ConstructiveNbhFrame Unit := ⟨fun _ ↦ {∅}⟩
  have hF : SatisfiesExtFrameConds ({.N, .K} : Set ExtAxiom) F :=
    { continual := fun _ _ _ _ ↦ ⟨∅, rfl⟩
      nonempty_of_N := fun _ _ ↦ ⟨∅, rfl⟩
      not_empty_mem_of_P := fun h ↦ by simp at h
      mem_of_T := fun h ↦ by simp at h
      inter_nonempty_of_D := fun h ↦ by simp at h
      inter_mem_of_K := fun _ _ _ h₁ _ h₂ ↦ by
        rw [Set.mem_singleton_iff.mp h₁, Set.mem_singleton_iff.mp h₂, Set.inter_self]; rfl }
  have hval := imExtProves_sound_of_frameConds hF hprov (fun _ ↦ ⊥) ()
  rw [axP_def, forces_diam] at hval
  obtain ⟨u, hu, _⟩ := hval le_rfl ∅ rfl
  exact hu

private theorem not_imExtProves_axD (p₀ : P) :
    ¬ IMExtProves ({.N, .P} : Set ExtAxiom) (axD (Formula.var p₀)) := by
  intro hprov
  let F : ConstructiveNbhFrame DiscTwo := ⟨fun _ ↦ {{.w0}, {.w1}}⟩
  have hF : SatisfiesExtFrameConds ({.N, .P} : Set ExtAxiom) F :=
    { continual := fun _ _ _ _ ↦ ⟨{.w0}, Or.inl rfl⟩
      nonempty_of_N := fun _ _ ↦ ⟨{.w0}, Or.inl rfl⟩
      not_empty_mem_of_P := fun _ _ h ↦ by
        rcases h with h | h
        · exact Set.singleton_ne_empty DiscTwo.w0 h.symm
        · exact Set.singleton_ne_empty DiscTwo.w1 h.symm
      mem_of_T := fun h ↦ by simp at h
      inter_nonempty_of_D := fun h ↦ by simp at h
      inter_mem_of_K := fun h ↦ by simp at h }
  let val : P → UpperSet DiscTwo := fun _ ↦ ⟨{.w0}, fun _ _ hle hw ↦ hle ▸ hw⟩
  let M : ConstructiveNbhModel P DiscTwo := ⟨F, val⟩
  have hval := imExtProves_sound_of_frameConds hF hprov M.val .w0
  rw [axD_def, forces_imp] at hval
  have hBox : Forces M .w0 (Formula.var p₀).box := by
    rw [forces_box]; intro v hv
    rw [DiscTwo.le_iff] at hv; subst hv
    refine ⟨{.w0}, Or.inl rfl, fun u hu ↦ ?_⟩
    rw [forces_var]; exact Set.mem_singleton_iff.mp hu
  have hDiam := hval le_rfl hBox
  rw [forces_diam] at hDiam
  obtain ⟨u, hu, hup⟩ := hDiam le_rfl {.w1} (Or.inr rfl)
  rw [forces_var] at hup
  have hu1 : u = .w1 := Set.mem_singleton_iff.mp hu
  have hu0 : u = .w0 := hup
  exact DiscTwo.noConfusion (hu0.symm.trans hu1)

private theorem not_imExtProves_axT (p₀ : P) :
    ¬ IMExtProves ({.N, .P, .D, .K} : Set ExtAxiom) (axT (Formula.var p₀)) := by
  intro hprov
  let F : ConstructiveNbhFrame DiscTwo := ⟨fun _ ↦ {{.w0}}⟩
  have hF : SatisfiesExtFrameConds ({.N, .P, .D, .K} : Set ExtAxiom) F :=
    { continual := fun _ _ _ _ ↦ ⟨{.w0}, rfl⟩
      nonempty_of_N := fun _ _ ↦ ⟨{.w0}, rfl⟩
      not_empty_mem_of_P := fun _ _ h ↦
        Set.singleton_ne_empty DiscTwo.w0 (Set.mem_singleton_iff.mp h).symm
      mem_of_T := fun h ↦ by simp at h
      inter_nonempty_of_D := fun _ _ _ h₁ _ h₂ ↦ by
        rw [Set.mem_singleton_iff.mp h₁, Set.mem_singleton_iff.mp h₂, Set.inter_self]
        exact ⟨.w0, rfl⟩
      inter_mem_of_K := fun _ _ _ h₁ _ h₂ ↦ by
        rw [Set.mem_singleton_iff.mp h₁, Set.mem_singleton_iff.mp h₂, Set.inter_self]; rfl }
  let val : P → UpperSet DiscTwo := fun _ ↦ ⟨{.w0}, fun _ _ hle hw ↦ hle ▸ hw⟩
  let M : ConstructiveNbhModel P DiscTwo := ⟨F, val⟩
  have hval := imExtProves_sound_of_frameConds hF hprov M.val .w1
  rw [axT_def, axTBox_def, forces_and, forces_imp] at hval
  have hBox : Forces M .w1 (Formula.var p₀).box := by
    rw [forces_box]; intro v hv
    rw [DiscTwo.le_iff] at hv; subst hv
    refine ⟨{.w0}, rfl, fun u hu ↦ ?_⟩
    rw [forces_var]; exact Set.mem_singleton_iff.mp hu
  have hw1 := hval.1 le_rfl hBox
  rw [forces_var] at hw1
  exact DiscTwo.noConfusion hw1

private theorem not_imExtProves_axK (p₀ : P) :
    let φ : Formula P := (Formula.var p₀).or (Formula.var p₀).diam.neg
    let ψ : Formula P := (Formula.var p₀).neg
    ¬ IMExtProves ({.N, .P, .D, .T} : Set ExtAxiom) (axK φ (φ.and ψ)) := by
  intro φ ψ hprov
  let neigh : DiscThree → Set (Set DiscThree)
    | .w0 => {{.w0, .w1}, {.w0, .w2}}
    | .w1 => {{.w1}}
    | .w2 => {{.w1, .w2}}
  let F : ConstructiveNbhFrame DiscThree := ⟨neigh⟩
  have hN : ∀ w : DiscThree, (F.neigh w).Nonempty := by
    rintro (w | w | w)
    · exact ⟨{.w0, .w1}, Or.inl rfl⟩
    · exact ⟨{.w1}, rfl⟩
    · exact ⟨{.w1, .w2}, rfl⟩
  have hT : ∀ w : DiscThree, ∀ U ∈ F.neigh w, w ∈ U := by
    rintro (w | w | w) U hU
    · rcases hU with rfl | rfl <;> simp
    · rcases hU with rfl; simp
    · rcases hU with rfl; simp
  have hF : SatisfiesExtFrameConds ({.N, .P, .D, .T} : Set ExtAxiom) F :=
    { continual := fun _ v _ _ ↦ hN v
      nonempty_of_N := fun _ ↦ hN
      not_empty_mem_of_P := fun _ w hEmp ↦ hT w ∅ hEmp
      mem_of_T := fun _ ↦ hT
      inter_nonempty_of_D := fun _ w _ h₁ _ h₂ ↦ ⟨w, hT w _ h₁, hT w _ h₂⟩
      inter_mem_of_K := fun h ↦ by simp at h }
  let val : P → UpperSet DiscThree := fun _ ↦ ⟨{.w1}, fun _ _ hle hw ↦ hle ▸ hw⟩
  let M : ConstructiveNbhModel P DiscThree := ⟨F, val⟩
  have hφ0 : Forces M .w0 φ := by
    dsimp only [φ]
    rw [forces_or, forces_neg]
    refine Or.inr fun v hv hDiam ↦ ?_
    rw [DiscThree.le_iff] at hv; subst hv
    rw [forces_diam] at hDiam
    obtain ⟨u, hu, hup⟩ := hDiam le_rfl {.w0, .w2} (Or.inr rfl)
    rw [forces_var] at hup
    have hu1 : u = .w1 := hup
    subst hu1
    simp at hu
  have hφ1 : Forces M .w1 φ := by
    dsimp only [φ]; rw [forces_or, forces_var]; exact Or.inl rfl
  have hNotφ2 : ¬ Forces M .w2 φ := by
    dsimp only [φ]; rw [forces_or, forces_var, forces_neg]
    rintro (hp | hneg)
    · exact DiscThree.noConfusion hp
    · apply hneg le_rfl
      rw [forces_diam]
      intro v hv U hU
      rw [DiscThree.le_iff] at hv; subst hv; rcases hU with rfl
      exact ⟨.w1, by simp, by rw [forces_var]; rfl⟩
  have hψ0 : Forces M .w0 ψ := by
    dsimp only [ψ]; rw [forces_neg]; intro v hv hp
    rw [DiscThree.le_iff] at hv; subst hv
    rw [forces_var] at hp; exact DiscThree.noConfusion hp
  have hNotψ1 : ¬ Forces M .w1 ψ := by
    dsimp only [ψ]; rw [forces_neg]; intro hneg
    exact hneg le_rfl (by rw [forces_var]; rfl)
  have hval := imExtProves_sound_of_frameConds hF hprov M.val .w0
  rw [axK_def, axKBox_def, forces_and, forces_imp] at hval
  have hBoxImp : Forces M .w0 (φ.imp (φ.and ψ)).box := by
    rw [forces_box]; intro v hv
    rw [DiscThree.le_iff] at hv; subst hv
    refine ⟨{.w0, .w2}, Or.inr rfl, fun u hu ↦ ?_⟩
    rw [forces_imp]; intro w hwu huφ
    rw [DiscThree.le_iff] at hwu; subst hwu
    rw [forces_and]
    rcases hu with rfl | h2
    · exact ⟨hφ0, hψ0⟩
    · rw [Set.mem_singleton_iff.mp h2] at huφ
      exact absurd huφ hNotφ2
  have hBoxφ : Forces M .w0 φ.box := by
    rw [forces_box]; intro v hv
    rw [DiscThree.le_iff] at hv; subst hv
    refine ⟨{.w0, .w1}, Or.inl rfl, fun u hu ↦ ?_⟩
    rcases hu with rfl | h1
    · exact hφ0
    · rw [Set.mem_singleton_iff.mp h1]; exact hφ1
  have hImp2 := hval.1 le_rfl hBoxImp
  rw [forces_imp] at hImp2
  have hBoxAnd := hImp2 le_rfl hBoxφ
  rw [forces_box] at hBoxAnd
  obtain ⟨U, hU, hUand⟩ := hBoxAnd le_rfl
  rcases hU with rfl | rfl
  · have h1 := hUand .w1 (by simp); rw [forces_and] at h1; exact hNotψ1 h1.2
  · have h2 := hUand .w2 (by simp); rw [forces_and] at h2; exact hNotφ2 h2.1

/-- Over any nonempty proposition-letter type `P`, the 14 canonical extension systems in
`canonical14Systems` are pairwise deductively inequivalent. -/
theorem imExtProves_equiv_iff_eq_of_mem_canonical14Systems [Nonempty P]
    {A₁ A₂ : Finset ExtAxiom} (h₁ : A₁ ∈ canonical14Systems) (h₂ : A₂ ∈ canonical14Systems) :
    (∀ φ : Formula P, IMExtProves (A₁ : Set ExtAxiom) φ ↔ IMExtProves (A₂ : Set ExtAxiom) φ) ↔
      A₁ = A₂ := by
  refine ⟨fun heq ↦ ?_, fun h _ ↦ by rw [h]⟩
  obtain ⟨p₀⟩ := ‹Nonempty P›
  let φK : Formula P := (Formula.var p₀).or (Formula.var p₀).diam.neg
  let ψK : Formula P := (Formula.var p₀).neg
  have hAxMem : ∀ {A : Finset ExtAxiom} {a : ExtAxiom} (ha : a ∈ A) (χ : Formula P),
      χ ∈ extAxiomInstances a → IMExtProves (A : Set ExtAxiom) χ := fun ha χ hm ↦
    (imExtProves_def _ χ).mpr (HilbertProv.ax (extAxiomSet_subset_imExtAxioms _
      (mem_extAxiomSet_iff.mpr ⟨_, ha, hm⟩)))
  have hN_iff : ∀ {A : Finset ExtAxiom},
      IMExtProves (A : Set ExtAxiom) (axN : Formula P) ↔ .N ∈ A := by
    intro A; refine ⟨fun hp ↦ ?_, fun hN ↦ hAxMem hN axN (by simp)⟩
    by_contra hnot
    have hsub : (A : Set ExtAxiom) ⊆ {.P, .D, .T, .K} := by
      intro x hx; cases x <;> simp_all
    exact not_imExtProves_axN (imExtProves_mono hsub hp)
  have hK_iff : ∀ {A : Finset ExtAxiom},
      IMExtProves (A : Set ExtAxiom) (axK φK (φK.and ψK)) ↔ .K ∈ A := by
    intro A; refine ⟨fun hp ↦ ?_, fun hK ↦ hAxMem hK _ (by simp)⟩
    by_contra hnot
    have hsub : (A : Set ExtAxiom) ⊆ {.N, .P, .D, .T} := by
      intro x hx; cases x <;> simp_all
    exact not_imExtProves_axK p₀ (imExtProves_mono hsub hp)
  have hT_iff : ∀ {A : Finset ExtAxiom},
      IMExtProves (A : Set ExtAxiom) (axT (Formula.var p₀)) ↔ .T ∈ A := by
    intro A; refine ⟨fun hp ↦ ?_, fun hT ↦ hAxMem hT _ (by simp)⟩
    by_contra hnot
    have hsub : (A : Set ExtAxiom) ⊆ {.N, .P, .D, .K} := by
      intro x hx; cases x <;> simp_all
    exact not_imExtProves_axT p₀ (imExtProves_mono hsub hp)
  have hN_eq : (.N ∈ A₁) ↔ (.N ∈ A₂) := hN_iff.symm.trans ((heq axN).trans hN_iff)
  have hK_eq : (.K ∈ A₁) ↔ (.K ∈ A₂) := hK_iff.symm.trans ((heq _).trans hK_iff)
  have hT_eq : (.T ∈ A₁) ↔ (.T ∈ A₂) := hT_iff.symm.trans ((heq _).trans hT_iff)
  have hP_iff : ∀ {A : Finset ExtAxiom}, A ∈ canonical14Systems →
      (IMExtProves (A : Set ExtAxiom) (axP : Formula P) ↔ (.P ∈ A ∨ .D ∈ A ∨ .T ∈ A)) := by
    intro A hA; refine ⟨fun hp ↦ ?_, fun hPDT ↦ ?_⟩
    · by_contra hnot; push Not at hnot
      have hsub : (A : Set ExtAxiom) ⊆ {.N, .K} := by
        intro x hx; cases x <;> simp_all
      exact not_imExtProves_axP (imExtProves_mono hsub hp)
    · rcases hPDT with hP | hD | hT
      · exact hAxMem hP axP (by simp)
      · exact imExtProves_mono (Set.singleton_subset_iff.mpr hD) im_d_proves_p
      · exact imExtProves_mono (Set.singleton_subset_iff.mpr hT) im_t_proves_p
  have hNoKP : ∀ {A : Finset ExtAxiom}, A ∈ canonical14Systems → .K ∈ A → .P ∉ A := by
    intro A hA
    simp only [canonical14Systems_def, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> decide
  have hNoTD : ∀ {A : Finset ExtAxiom}, A ∈ canonical14Systems → .T ∈ A → .D ∉ A ∧ .P ∉ A := by
    intro A hA
    simp only [canonical14Systems_def, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> decide
  have hNoDP : ∀ {A : Finset ExtAxiom}, A ∈ canonical14Systems → .D ∈ A → .P ∉ A := by
    intro A hA
    simp only [canonical14Systems_def, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> decide
  have hD_iff : ∀ {A : Finset ExtAxiom}, A ∈ canonical14Systems → .T ∉ A →
      (.P ∈ A ∨ .D ∈ A) → (IMExtProves (A : Set ExtAxiom) (axD (Formula.var p₀)) ↔ .D ∈ A) := by
    intro A hA hNotT _
    refine ⟨fun hp ↦ ?_, fun hD ↦ hAxMem hD _ (by simp)⟩
    by_contra hNotD
    have hNotK : .K ∉ A := by
      intro hK
      rcases ‹.P ∈ A ∨ .D ∈ A› with hP | hD
      · exact hNoKP hA hK hP
      · exact hNotD hD
    have hSubNP : (A : Set ExtAxiom) ⊆ {.N, .P} := by
      intro x hx; cases x <;> simp_all
    exact not_imExtProves_axD p₀ (imExtProves_mono hSubNP hp)
  have hPDT_eq : (.P ∈ A₁ ∨ .D ∈ A₁ ∨ .T ∈ A₁) ↔ (.P ∈ A₂ ∨ .D ∈ A₂ ∨ .T ∈ A₂) :=
    (hP_iff h₁).symm.trans ((heq axP).trans (hP_iff h₂))
  by_cases hT₁ : .T ∈ A₁
  · have hT₂ : .T ∈ A₂ := hT_eq.mp hT₁
    have ⟨hNoD₁, hNoP₁⟩ := hNoTD h₁ hT₁
    have ⟨hNoD₂, hNoP₂⟩ := hNoTD h₂ hT₂
    ext x; cases x <;> simp_all
  · have hT₂ : .T ∉ A₂ := fun h ↦ hT₁ (hT_eq.mpr h)
    by_cases hPD₁ : .P ∈ A₁ ∨ .D ∈ A₁
    · have hPD₂ : .P ∈ A₂ ∨ .D ∈ A₂ := by
        rcases hPDT_eq.mp (Or.elim hPD₁ Or.inl (Or.inr ∘ Or.inl)) with hP | hD | hT
        · exact Or.inl hP
        · exact Or.inr hD
        · exact absurd hT hT₂
      have hD_eq : (.D ∈ A₁) ↔ (.D ∈ A₂) :=
        (hD_iff h₁ hT₁ hPD₁).symm.trans ((heq _).trans (hD_iff h₂ hT₂ hPD₂))
      by_cases hD₁ : .D ∈ A₁
      · have hD₂ : .D ∈ A₂ := hD_eq.mp hD₁
        have hNoP₁ := hNoDP h₁ hD₁
        have hNoP₂ := hNoDP h₂ hD₂
        ext x; cases x <;> simp_all
      · have hD₂ : .D ∉ A₂ := fun h ↦ hD₁ (hD_eq.mpr h)
        have hP₁ : .P ∈ A₁ := hPD₁.resolve_right hD₁
        have hP₂ : .P ∈ A₂ := hPD₂.resolve_right hD₂
        ext x; cases x <;> simp_all
    · push Not at hPD₁
      have hPD₂ : .P ∉ A₂ ∧ .D ∉ A₂ := by
        refine ⟨fun hP ↦ ?_, fun hD ↦ ?_⟩
        · rcases hPDT_eq.mpr (Or.inl hP) with h | h | h
          · exact hPD₁.1 h
          · exact hPD₁.2 h
          · exact hT₁ h
        · rcases hPDT_eq.mpr (Or.inr (Or.inl hD)) with h | h | h
          · exact hPD₁.1 h
          · exact hPD₁.2 h
          · exact hT₁ h
      ext x; cases x <;> simp_all

end Separation

end Papers.arxiv_2606_31870

end

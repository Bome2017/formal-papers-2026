module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Roque Freire, Manuel António
   Martins, "Regular non-normal modal classicalities", arXiv:2602.20287,
   https://arxiv.org/abs/2602.20287. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20287.FourEightDefs

/-!
# Super Out-of-the-Bubble Frames and Extended Modal Language Characterizations

This module formalizes the second half of Section 5 on $(8\text{-}4)$ modal frame correspondence
and extended modal operators under standard Lean axioms:

1. **Super out-of-the-bubble (`MLFrame.IsSuperOutOfBubble`)**: definition on general many-logics
   modal frames and its subalgebra-index characterization on `FourEightFrame`.
2. **Undefinability of `IsSuperOutOfBubble` in $\mathcal{L}^{\Box,\circ}$**: explicit seven-world
   $(8\text{-}4)$-frames `soobFrameF` (super out of the bubble) and `soobFrameFPrime` (not super
   out of the bubble) validating identical $\mathcal{L}^{\Box,\circ}$-formulas, proving that no
   formula or set of formulas characterizes `IsSuperOutOfBubble`.
3. **Characterization of `IsSuperOutOfBubble ∧ rel.IsEuclidean` in $\mathcal{L}^{\Box,\circ}$**:
   explicit formula `soobEuclideanFormula r p q` ($p \neq q$) valid on a `FourEightFrame` iff the
   frame is both super out of the bubble and Euclidean, with concrete `Fin 3` frame witnesses.
4. **Extended modal language (`ExtModalFormula`) with $\blacksquare$ (`eqBox`) and $\boxminus$
   (`diffBox`)**: semantics on general many-logics modal structures, frame correspondence for
   `MLFrame.IsTransThroughEq` via $\Box \varphi \to \blacksquare \blacksquare \varphi$ and for
   `MLFrame.IsTransThroughDiff` via
   $\Box \varphi \to \boxminus \blacksquare (\circ \varphi \land \varphi)$ on `FourEightFrame`,
   and the `LiteralB8` counterexample showing failure when cross-subalgebra down-interpretation of
   coatoms remains designated.

## Main declarations

- `Papers.arxiv_2602_20287.MLFrame.IsSuperOutOfBubble`,
  `Papers.arxiv_2602_20287.MLFrame.isSuperOutOfBubble_iff_forall_succ_three_subalgs`:
  super out-of-the-bubble frame condition and its three-subalgebra characterization.
- `Papers.arxiv_2602_20287.soobRel`, `Papers.arxiv_2602_20287.soobFrameF`,
  `Papers.arxiv_2602_20287.soobFrameFPrime`,
  `Papers.arxiv_2602_20287.validFourEight_soobFrameF_iff`,
  `Papers.arxiv_2602_20287.not_exists_formula_char_isSuperOutOfBubble`,
  `Papers.arxiv_2602_20287.not_exists_set_char_isSuperOutOfBubble`: seven-world frame pair and
  undefinability of `IsSuperOutOfBubble` in $\mathcal{L}^{\Box,\circ}$.
- `Papers.arxiv_2602_20287.soobEuclideanFormula`,
  `Papers.arxiv_2602_20287.validFourEight_soobEuclideanFormula_iff`,
  `Papers.arxiv_2602_20287.soob_and_isEuclidean_iff_validFourEight`,
  `Papers.arxiv_2602_20287.exists_formula_char_soob_and_isEuclidean`: exact frame
  characterization of super out-of-the-bubble Euclidean $(8\text{-}4)$-frames.
- `Papers.arxiv_2602_20287.ExtModalFormula`, `Papers.arxiv_2602_20287.MLModel.evalExt`,
  `Papers.arxiv_2602_20287.MLFrame.ValidExtFourEight`: syntax and semantics of the extended
  modal language with $\blacksquare$ and $\boxminus$.
- `Papers.arxiv_2602_20287.MLFrame.IsTransThroughEq`,
  `Papers.arxiv_2602_20287.isTransThroughEq_iff_forall_validExtFourEight`,
  `Papers.arxiv_2602_20287.MLFrame.IsTransThroughDiff`,
  `Papers.arxiv_2602_20287.isTransThroughDiff_iff_forall_validExtFourEight`,
  `Papers.arxiv_2602_20287.exists_literalB8_isTransThroughDiff_not_validExt`: extended modal
  frame correspondence theorems and the `LiteralB8` counterexample.

## Source correspondence

- `main.tex` (`arXiv:2602.20287v1`, Section 5 `\label{sec_prop}`):
  - Lines 864–872: `MLFrame.IsSuperOutOfBubble`,
    `MLFrame.isSuperOutOfBubble_iff_forall_succ_three_subalgs`.
  - Lines 874–1066: `soobFrameF`, `soobFrameFPrime`,
    `isSuperOutOfBubble_soobFrameF`, `not_isSuperOutOfBubble_soobFrameFPrime`,
    `validFourEight_soobFrameF_iff`, `not_exists_formula_char_isSuperOutOfBubble`,
    `not_exists_set_char_isSuperOutOfBubble`.
  - Lines 1070–1076: `soobEuclideanFormula`, `validFourEight_soobEuclideanFormula_iff`,
    `soob_and_isEuclidean_iff_validFourEight`, `exists_formula_char_soob_and_isEuclidean`.
  - Lines 1080–1104: `MLFrame.IsTransThroughEq`, `ExtModalFormula.eqBox`, `MLModel.evalExt`,
    `isTransThroughEq_iff_forall_validExtFourEight`.
  - Lines 1106–1131: `MLFrame.IsTransThroughDiff`, `ExtModalFormula.diffBox`,
    `isTransThroughDiff_iff_forall_validExtFourEight`,
    `exists_literalB8_isTransThroughDiff_not_validExt`.

## Formalization Notes

- Section 5 (`main.tex`, lines 1070–1076): the unlabelled theorem following
  `\label{soobNotCharacterizable}` claims that no $\mathcal{L}^{\Box,\circ}$-formula characterizes
  frames that are both super out of the bubble and Euclidean, inferring frame validity from model
  validity $M' \vDash \varphi$ on a two-lattice canonical-model restriction. Model validity for a
  single valuation on $M'$ does not entail frame validity on its underlying frame; whenever `Var`
  contains two distinct variables $p \neq q$ (such as `Var = ℕ` in Section 4, line 341),
  `soobEuclideanFormula r p q` characterizes `F.IsSuperOutOfBubble ∧ F.rel.IsEuclidean` across all
  $(8\text{-}4)$-frames (`validFourEight_soobEuclideanFormula_iff`,
  `exists_formula_char_soob_and_isEuclidean`).
- Section 5 (`main.tex`, lines 1116–1131): the correspondence for `IsTransThroughDiff` relies on
  cross-subalgebra down-interpretation sending non-top elements to $\bot$; on `LiteralB8`
  (`Fin 3 → Bool`), `exists_literalB8_isTransThroughDiff_not_validExt` exhibits a three-world
  transitive frame refuting $\Box p \to \boxminus \blacksquare (\circ p \land p)$.
-/

public section

namespace Papers.arxiv_2602_20287

universe u v w

/-! ### Ultrafilter and `Fin 3` helpers for `EightFourVal` -/

private lemma fin3_ne_add_one (i : Fin 3) : i + 1 ≠ i := by fin_cases i <;> decide
private lemma fin3_ne_add_two (i : Fin 3) : i + 2 ≠ i := by fin_cases i <;> decide
private lemma fin3_add_one_ne_add_two (i : Fin 3) : i + 1 ≠ i + 2 := by fin_cases i <;> decide

private lemma fin3_eq_or_eq_of_pairwise_ne {i j₁ j₂ k : Fin 3}
    (h₁ : i ≠ j₁) (h₂ : i ≠ j₂) (h₁₂ : j₁ ≠ j₂) (hk : k ≠ i) : k = j₁ ∨ k = j₂ := by
  fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;> fin_cases k <;> simp_all

private lemma fin3_exists_third {i j : Fin 3} (hij : j ≠ i) :
    ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧ ∀ m : Fin 3, m ≠ j → m = i ∨ m = k := by
  revert hij; fin_cases i <;> fin_cases j <;> decide

private lemma mem_designated_iff_of_mem_subalg {i : Fin 3} {x : EightFourVal}
    (hx : x ∈ eightFourSubalg i) :
    x ∈ eightFourDesignated ↔ x = .top ∨ x = .mid i true := by
  rw [mem_eightFourSubalg_iff] at hx
  rw [mem_eightFourDesignated_iff]
  refine ⟨fun hd ↦ ?_, fun h ↦ ?_⟩
  · rcases hx with rfl | rfl | ⟨b, rfl⟩
    · rcases hd with h | ⟨_, h⟩ <;> cases h
    · exact Or.inl rfl
    · rcases hd with h | ⟨_, h⟩
      · cases h
      · injection h with _ hb; subst hb; exact Or.inr rfl
  · rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨i, rfl⟩

private lemma compl_mem_designated_iff_of_mem_subalg {i : Fin 3} {x : EightFourVal}
    (hx : x ∈ eightFourSubalg i) : xᶜ ∈ eightFourDesignated ↔ x ∉ eightFourDesignated := by
  rw [mem_designated_iff_of_mem_subalg (compl_mem_eightFourSubalg hx),
    mem_designated_iff_of_mem_subalg hx]
  rw [mem_eightFourSubalg_iff] at hx
  rcases hx with rfl | rfl | ⟨_ | _, rfl⟩ <;> simp

private lemma inf_mem_designated_iff_of_mem_subalg {i : Fin 3} {x y : EightFourVal}
    (hx : x ∈ eightFourSubalg i) (hy : y ∈ eightFourSubalg i) :
    x ⊓ y ∈ eightFourDesignated ↔ x ∈ eightFourDesignated ∧ y ∈ eightFourDesignated := by
  rw [mem_designated_iff_of_mem_subalg ((eightFourSubalg i).infClosed hx hy),
    mem_designated_iff_of_mem_subalg hx, mem_designated_iff_of_mem_subalg hy]
  rw [mem_eightFourSubalg_iff] at hx hy
  rcases hx with rfl | rfl | ⟨_ | _, rfl⟩ <;> rcases hy with rfl | rfl | ⟨_ | _, rfl⟩ <;> simp

private lemma sup_mem_designated_iff_of_mem_subalg {i : Fin 3} {x y : EightFourVal}
    (hx : x ∈ eightFourSubalg i) (hy : y ∈ eightFourSubalg i) :
    x ⊔ y ∈ eightFourDesignated ↔ x ∈ eightFourDesignated ∨ y ∈ eightFourDesignated := by
  rw [mem_designated_iff_of_mem_subalg ((eightFourSubalg i).supClosed hx hy),
    mem_designated_iff_of_mem_subalg hx, mem_designated_iff_of_mem_subalg hy]
  rw [mem_eightFourSubalg_iff] at hx hy
  rcases hx with rfl | rfl | ⟨_ | _, rfl⟩ <;> rcases hy with rfl | rfl | ⟨_ | _, rfl⟩ <;> simp

private lemma imp_mem_designated_iff_of_mem_subalg {i : Fin 3} {x y : EightFourVal}
    (hx : x ∈ eightFourSubalg i) (hy : y ∈ eightFourSubalg i) :
    xᶜ ⊔ y ∈ eightFourDesignated ↔ (x ∈ eightFourDesignated → y ∈ eightFourDesignated) := by
  classical
  rw [sup_mem_designated_iff_of_mem_subalg (compl_mem_eightFourSubalg hx) hy,
    compl_mem_designated_iff_of_mem_subalg hx, imp_iff_not_or]

private lemma sInf_mem_designated_iff_of_subset_subalg {i : Fin 3} {S : Set EightFourVal}
    (hS : S ⊆ eightFourSubalg i) :
    sInf S ∈ eightFourDesignated ↔ ∀ x ∈ S, x ∈ eightFourDesignated := by
  rw [mem_designated_iff_of_mem_subalg ((eightFourSubalg i).sInfClosed hS)]
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ?_⟩
  · rw [mem_designated_iff_of_mem_subalg (hS hx)]
    have hle := (EightFourVal.le_iff _ _).mp (sInf_le hx)
    rcases h with htop | hmid
    · rw [htop] at hle
      rcases hle with hc | ht | ht
      · cases hc
      · exact Or.inl ht
      · exact Or.inl ht.symm
    · rw [hmid] at hle
      rcases hle with hc | ht | hm
      · cases hc
      · exact Or.inl ht
      · exact Or.inr hm.symm
  · have hge : EightFourVal.mid i true ≤ sInf S := le_sInf fun x hx ↦ by
      rcases (mem_designated_iff_of_mem_subalg (hS hx)).mp (h x hx) with rfl | rfl
      · exact EightFourVal.le_top_eq _
      · exact le_rfl
    rcases (EightFourVal.le_iff _ _).mp hge with hc | ht | hm
    · cases hc
    · exact Or.inl ht
    · exact Or.inr hm.symm

private lemma sInf_downInterp_mem_designated_iff {α : Type*} (i : Fin 3)
    (f : α → EightFourVal) (P : Set α) :
    sInf ((fun u ↦ downInterp (eightFourSubalg i) (f u)) '' P) ∈ eightFourDesignated ↔
      ∀ u ∈ P, downInterp (eightFourSubalg i) (f u) ∈ eightFourDesignated := by
  rw [sInf_mem_designated_iff_of_subset_subalg
    (by rintro _ ⟨_, -, rfl⟩; exact downInterp_mem _ _)]
  exact ⟨fun h u hu ↦ h _ ⟨u, hu, rfl⟩, by rintro h _ ⟨u, hu, rfl⟩; exact h u hu⟩

private lemma downInterp_mem_designated_iff (i : Fin 3) (y : EightFourVal) :
    downInterp (eightFourSubalg i) y ∈ eightFourDesignated ↔ y = .top ∨ y = .mid i true := by
  rw [mem_designated_iff_of_mem_subalg (downInterp_mem (eightFourSubalg i) y)]
  rcases y with _ | _ | ⟨j, b⟩
  · rw [← EightFourVal.bot_def, downInterp_bot, EightFourVal.bot_def]
  · rw [← EightFourVal.top_def, downInterp_top, EightFourVal.top_def]
  · rw [downInterp_eightFourSubalg_mid]
    split_ifs with hji
    · subst hji; cases b <;> simp
    · simp [hji]

private lemma lat_eq_iff_latIdx_eq {W : Type w} (F : FourEightFrame W) (w u : W) :
    F.lat w = F.lat u ↔ F.latIdx w = F.latIdx u := by
  rw [← F.eightFourSubalg_latIdx w, ← F.eightFourSubalg_latIdx u]
  exact ⟨fun h ↦ eightFourSubalg_injective h, fun h ↦ congrArg eightFourSubalg h⟩

private lemma evalModalBall_mem_latIdx {W : Type w} {Var : Type u}
    (M : FourEightModel W Var) (w : W) (φ : ModalBallFormula Var) :
    M.evalModalBall w φ ∈ eightFourSubalg (M.toMLFrame.latIdx w) := by
  rw [M.toMLFrame.eightFourSubalg_latIdx w]
  exact M.evalModalBall_mem w φ

private lemma validFourEight_iff {W : Type w} {Var : Type u} {F : FourEightFrame W}
    {φ : ModalBallFormula Var} :
    F.ValidFourEight φ ↔
      ∀ (v : W → Var → EightFourVal) (hv : ∀ w p, v w p ∈ F.lat w) (w : W),
        (MLModel.mk F v hv).evalModalBall w φ ∈ eightFourDesignated := by
  rw [MLFrame.validFourEight_def, MLFrame.validBall_def]
  simp only [MLModel.validBall_iff]

private lemma validFourEight_and_iff {W : Type w} {Var : Type u} {F : FourEightFrame W}
    {α β : ModalBallFormula Var} :
    F.ValidFourEight (α.and β) ↔ F.ValidFourEight α ∧ F.ValidFourEight β := by
  simp only [validFourEight_iff, FourEightModel.evalModalBall_and_eq]
  refine ⟨fun h ↦ ⟨fun v hv w ↦ ?_, fun v hv w ↦ ?_⟩, fun ⟨hα, hβ⟩ v hv w ↦ ?_⟩
  · exact ((inf_mem_designated_iff_of_mem_subalg (evalModalBall_mem_latIdx _ w α)
      (evalModalBall_mem_latIdx _ w β)).mp (h v hv w)).1
  · exact ((inf_mem_designated_iff_of_mem_subalg (evalModalBall_mem_latIdx _ w α)
      (evalModalBall_mem_latIdx _ w β)).mp (h v hv w)).2
  · exact (inf_mem_designated_iff_of_mem_subalg (evalModalBall_mem_latIdx _ w α)
      (evalModalBall_mem_latIdx _ w β)).mpr ⟨hα v hv w, hβ v hv w⟩

/-! ### Super out-of-the-bubble frames -/

section SuperOutOfBubble

variable {L : Type v} [CompleteLattice L] {LAT : Set (CompleteSublattice L)} {W : Type w}

/-- A many-logics modal frame $F$ is *super out of the bubble* if every world that accesses at
least one world accesses some world with a different lattice, and whenever $w$ accesses $w'$ with
$I(w) \neq I(w')$, $w$ also accesses some world $w''$ whose lattice differs from both $I(w)$ and
$I(w')$. -/
def MLFrame.IsSuperOutOfBubble (F : MLFrame LAT W) : Prop :=
  (∀ w : W, (∃ u : W, (w, u) ∈ F.rel) → ∃ w' : W, (w, w') ∈ F.rel ∧ F.lat w ≠ F.lat w') ∧
    (∀ w w' : W, (w, w') ∈ F.rel → F.lat w ≠ F.lat w' →
      ∃ w'' : W, (w, w'') ∈ F.rel ∧ F.lat w ≠ F.lat w'' ∧ F.lat w' ≠ F.lat w'')

lemma MLFrame.isSuperOutOfBubble_def (F : MLFrame LAT W) :
    F.IsSuperOutOfBubble =
      ((∀ w : W, (∃ u : W, (w, u) ∈ F.rel) → ∃ w' : W, (w, w') ∈ F.rel ∧ F.lat w ≠ F.lat w') ∧
        (∀ w w' : W, (w, w') ∈ F.rel → F.lat w ≠ F.lat w' →
          ∃ w'' : W, (w, w'') ∈ F.rel ∧ F.lat w ≠ F.lat w'' ∧ F.lat w' ≠ F.lat w'')) := by
  rfl

@[simp, grind =]
theorem MLFrame.isSuperOutOfBubble_iff {F : MLFrame LAT W} :
    F.IsSuperOutOfBubble ↔
      (∀ w : W, (∃ u : W, (w, u) ∈ F.rel) → ∃ w' : W, (w, w') ∈ F.rel ∧ F.lat w ≠ F.lat w') ∧
        (∀ w w' : W, (w, w') ∈ F.rel → F.lat w ≠ F.lat w' →
          ∃ w'' : W, (w, w'') ∈ F.rel ∧ F.lat w ≠ F.lat w'' ∧ F.lat w' ≠ F.lat w'') := by
  rfl

end SuperOutOfBubble

/-- On a `FourEightFrame`, `IsSuperOutOfBubble` holds if and only if every world $w$ with at least
one accessible successor accesses a world of subalgebra index $j$ for every
$j \neq \mathrm{latIdx}\,w$ in $\mathrm{Fin}\,3$. -/
theorem MLFrame.isSuperOutOfBubble_iff_forall_succ_three_subalgs {W : Type w}
    (F : FourEightFrame W) :
    F.IsSuperOutOfBubble ↔
      ∀ w : W, (∃ u : W, (w, u) ∈ F.rel) →
        ∀ j : Fin 3, j ≠ F.latIdx w → ∃ u : W, (w, u) ∈ F.rel ∧ F.latIdx u = j := by
  rw [MLFrame.isSuperOutOfBubble_iff]
  refine ⟨fun ⟨h₁, h₂⟩ w hex j hj ↦ ?_, fun h ↦ ⟨fun w hex ↦ ?_, fun w w' hww' hne ↦ ?_⟩⟩
  · obtain ⟨w', hww', hne'⟩ := h₁ w hex
    obtain ⟨w'', hww'', hne'', hne₁₂⟩ := h₂ w w' hww' hne'
    have hi₁ : F.latIdx w ≠ F.latIdx w' := mt (lat_eq_iff_latIdx_eq F w w').mpr hne'
    have hi₂ : F.latIdx w ≠ F.latIdx w'' := mt (lat_eq_iff_latIdx_eq F w w'').mpr hne''
    have hi₁₂ : F.latIdx w' ≠ F.latIdx w'' := mt (lat_eq_iff_latIdx_eq F w' w'').mpr hne₁₂
    rcases fin3_eq_or_eq_of_pairwise_ne hi₁ hi₂ hi₁₂ hj with rfl | rfl
    · exact ⟨w', hww', rfl⟩
    · exact ⟨w'', hww'', rfl⟩
  · obtain ⟨w', hww', hj'⟩ := h w hex (F.latIdx w + 1) (fin3_ne_add_one (F.latIdx w))
    refine ⟨w', hww', ?_⟩
    rw [Ne, lat_eq_iff_latIdx_eq, hj']
    exact (fin3_ne_add_one (F.latIdx w)).symm
  · have hi' : F.latIdx w' ≠ F.latIdx w :=
      fun heq ↦ hne ((lat_eq_iff_latIdx_eq F w w').mpr heq.symm)
    obtain ⟨k, hki, hkj, -⟩ := fin3_exists_third hi'
    obtain ⟨w'', hww'', hk⟩ := h w ⟨w', hww'⟩ k hki
    refine ⟨w'', hww'', ?_, ?_⟩
    · rw [Ne, lat_eq_iff_latIdx_eq, hk]; exact hki.symm
    · rw [Ne, lat_eq_iff_latIdx_eq, hk]; exact hkj.symm

/-! ### Undefinability of `IsSuperOutOfBubble` in $\mathcal{L}^{\Box,\circ}$ -/

/-- Shared accessibility relation on `Fin 7` for the seven-world counterexample frames:
world $0$ accesses $1$ and $4$, while $\{1, 2, 3\}$ and $\{4, 5, 6\}$ each form irreflexive
bidirectional $3$-cliques. -/
def soobRel : SetRel (Fin 7) (Fin 7) :=
  {p : Fin 7 × Fin 7 |
    (p.1 = 0 ∧ (p.2 = 1 ∨ p.2 = 4)) ∨
      ((p.1 = 1 ∨ p.1 = 2 ∨ p.1 = 3) ∧ (p.2 = 1 ∨ p.2 = 2 ∨ p.2 = 3) ∧ p.1 ≠ p.2) ∨
      ((p.1 = 4 ∨ p.1 = 5 ∨ p.1 = 6) ∧ (p.2 = 4 ∨ p.2 = 5 ∨ p.2 = 6) ∧ p.1 ≠ p.2)}

@[simp]
theorem mem_soobRel_iff {w u : Fin 7} :
    (w, u) ∈ soobRel ↔
      (w = 0 ∧ (u = 1 ∨ u = 4)) ∨
        ((w = 1 ∨ w = 2 ∨ w = 3) ∧ (u = 1 ∨ u = 2 ∨ u = 3) ∧ w ≠ u) ∨
        ((w = 4 ∨ w = 5 ∨ w = 6) ∧ (u = 4 ∨ u = 5 ∨ u = 6) ∧ w ≠ u) := by
  rfl

/-- Subalgebra index assignment on `Fin 7` for the super out-of-the-bubble frame `soobFrameF`. -/
def soobLatIdxF : Fin 7 → Fin 3
  | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 2 | 4 => 2 | 5 => 0 | 6 => 1

/-- Subalgebra index assignment on `Fin 7` for the non-super-out-of-the-bubble frame
`soobFrameFPrime`, obtained by swapping subalgebras $B_1$ and $B_2$ on $\{1, 2, 3\}$. -/
def soobLatIdxFPrime : Fin 7 → Fin 3
  | 0 => 0 | 1 => 2 | 2 => 0 | 3 => 1 | 4 => 2 | 5 => 0 | 6 => 1

/-- Seven-world $(8\text{-}4)$-frame $F$ satisfying `IsSuperOutOfBubble`. -/
noncomputable def soobFrameF : FourEightFrame (Fin 7) where
  nonempty_worlds := ⟨0⟩
  rel := soobRel
  lat w := eightFourSubalg (soobLatIdxF w)
  lat_mem w := mem_eightFourLAT_iff.mpr ⟨soobLatIdxF w, rfl⟩

/-- Seven-world $(8\text{-}4)$-frame $F'$ sharing `soobRel` with `soobFrameF` that fails
`IsSuperOutOfBubble` at world $0$. -/
noncomputable def soobFrameFPrime : FourEightFrame (Fin 7) where
  nonempty_worlds := ⟨0⟩
  rel := soobRel
  lat w := eightFourSubalg (soobLatIdxFPrime w)
  lat_mem w := mem_eightFourLAT_iff.mpr ⟨soobLatIdxFPrime w, rfl⟩

@[simp]
private lemma latIdx_soobFrameF (w : Fin 7) : soobFrameF.latIdx w = soobLatIdxF w := by
  rw [MLFrame.latIdx_eq_iff]; rfl

@[simp]
private lemma latIdx_soobFrameFPrime (w : Fin 7) :
    soobFrameFPrime.latIdx w = soobLatIdxFPrime w := by
  rw [MLFrame.latIdx_eq_iff]; rfl

/-- The seven-world frame `soobFrameF` is super out of the bubble. -/
theorem isSuperOutOfBubble_soobFrameF : soobFrameF.IsSuperOutOfBubble := by
  rw [MLFrame.isSuperOutOfBubble_iff_forall_succ_three_subalgs]
  intro w _ j hj
  rw [latIdx_soobFrameF] at hj
  have hex : ∃ u : Fin 7, (w, u) ∈ soobRel ∧ soobLatIdxF u = j := by
    revert hj
    fin_cases w <;> fin_cases j <;> simp only [mem_soobRel_iff, soobLatIdxF] <;> decide
  obtain ⟨u, hwu, huj⟩ := hex
  exact ⟨u, hwu, by rw [latIdx_soobFrameF, huj]⟩

/-- The seven-world frame `soobFrameFPrime` is not super out of the bubble, since world $0$
($B_0$) accesses only worlds $1$ and $4$, both carrying subalgebra $B_2$. -/
theorem not_isSuperOutOfBubble_soobFrameFPrime : ¬ soobFrameFPrime.IsSuperOutOfBubble := by
  rw [MLFrame.isSuperOutOfBubble_iff_forall_succ_three_subalgs]
  intro h
  have hex0 : ∃ u : Fin 7, (0, u) ∈ soobFrameFPrime.rel := ⟨1, Or.inl ⟨rfl, Or.inl rfl⟩⟩
  have h01 : (1 : Fin 3) ≠ soobFrameFPrime.latIdx 0 := by rw [latIdx_soobFrameFPrime]; decide
  obtain ⟨u, hu_rel, hu_idx⟩ := h 0 hex0 1 h01
  rw [latIdx_soobFrameFPrime] at hu_idx
  change (0, u) ∈ soobRel at hu_rel
  fin_cases u <;> simp_all [soobLatIdxFPrime]

private def swap12Idx : Fin 3 → Fin 3
  | 0 => 0 | 1 => 2 | 2 => 1

private lemma swap12Idx_invol (i : Fin 3) : swap12Idx (swap12Idx i) = i := by
  fin_cases i <;> rfl

private def swap12Val : EightFourVal → EightFourVal
  | .bot => .bot | .top => .top | .mid i b => .mid (swap12Idx i) b

private lemma swap12Val_invol (x : EightFourVal) : swap12Val (swap12Val x) = x := by
  rcases x with _ | _ | ⟨i, b⟩ <;> simp [swap12Val, swap12Idx_invol]

private lemma swap12Val_le_iff (x y : EightFourVal) :
    swap12Val x ≤ swap12Val y ↔ x ≤ y := by
  rw [EightFourVal.le_iff, EightFourVal.le_iff]
  rcases x with _ | _ | ⟨i, b⟩ <;> rcases y with _ | _ | ⟨j, c⟩ <;>
    simp only [swap12Val, EightFourVal.mid.injEq, reduceCtorEq, or_true, true_or, false_or]
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;> decide

private lemma swap12Val_compl (x : EightFourVal) : swap12Val xᶜ = (swap12Val x)ᶜ := by
  rcases x with _ | _ | ⟨i, b⟩ <;> simp [swap12Val]

private lemma swap12Val_sup (x y : EightFourVal) :
    swap12Val (x ⊔ y) = swap12Val x ⊔ swap12Val y := by
  apply le_antisymm
  · rw [← swap12Val_le_iff, swap12Val_invol]
    exact sup_le
      ((swap12Val_le_iff _ _).mp (by rw [swap12Val_invol]; exact le_sup_left))
      ((swap12Val_le_iff _ _).mp (by rw [swap12Val_invol]; exact le_sup_right))
  · exact sup_le ((swap12Val_le_iff _ _).mpr le_sup_left)
      ((swap12Val_le_iff _ _).mpr le_sup_right)

private lemma swap12Val_inf (x y : EightFourVal) :
    swap12Val (x ⊓ y) = swap12Val x ⊓ swap12Val y := by
  apply le_antisymm
  · exact le_inf ((swap12Val_le_iff _ _).mpr inf_le_left)
      ((swap12Val_le_iff _ _).mpr inf_le_right)
  · rw [← swap12Val_le_iff, swap12Val_invol]
    exact le_inf
      ((swap12Val_le_iff _ _).mp (by rw [swap12Val_invol]; exact inf_le_left))
      ((swap12Val_le_iff _ _).mp (by rw [swap12Val_invol]; exact inf_le_right))

private lemma swap12Val_sInf (S : Set EightFourVal) :
    swap12Val (sInf S) = sInf (swap12Val '' S) := by
  apply le_antisymm
  · refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (swap12Val_le_iff _ _).mpr (sInf_le hx)
  · rw [← swap12Val_le_iff, swap12Val_invol]
    refine le_sInf fun x hx ↦ ?_
    rw [← swap12Val_invol x, swap12Val_le_iff]
    exact sInf_le ⟨x, hx, rfl⟩

private lemma swap12Val_latticeBallOp (x : EightFourVal) :
    swap12Val (latticeBallOp x) = latticeBallOp (swap12Val x) := by
  rcases x with _ | _ | ⟨i, b⟩ <;> simp [swap12Val]

private lemma swap12Val_mem_subalg_iff (i : Fin 3) (x : EightFourVal) :
    swap12Val x ∈ eightFourSubalg (swap12Idx i) ↔ x ∈ eightFourSubalg i := by
  rcases x with _ | _ | ⟨j, b⟩
  · simp [swap12Val]
  · simp [swap12Val]
  · simp only [swap12Val, mem_eightFourSubalg_iff, EightFourVal.mid.injEq, reduceCtorEq, false_or]
    refine ⟨fun ⟨c, hj, hb⟩ ↦ ⟨c, ?_, hb⟩, fun ⟨c, hj, hb⟩ ↦ ⟨c, congrArg swap12Idx hj, hb⟩⟩
    have := congrArg swap12Idx hj
    rwa [swap12Idx_invol, swap12Idx_invol] at this

private lemma swap12Val_downInterp (i : Fin 3) (x : EightFourVal) :
    swap12Val (downInterp (eightFourSubalg i) x) =
      downInterp (eightFourSubalg (swap12Idx i)) (swap12Val x) := by
  by_cases hx : x ∈ eightFourSubalg i
  · rw [downInterp_eq_self hx, downInterp_eq_self ((swap12Val_mem_subalg_iff i x).mpr hx)]
  · have hx' : swap12Val x ∉ eightFourSubalg (swap12Idx i) :=
      fun h ↦ hx ((swap12Val_mem_subalg_iff i x).mp h)
    rw [downInterp_eightFourSubalg_of_notMem hx, downInterp_eightFourSubalg_of_notMem hx']
    rfl

private lemma downInterp_subalg0_swap12Val (x : EightFourVal) :
    downInterp (eightFourSubalg 0) (swap12Val x) = downInterp (eightFourSubalg 0) x := by
  have h := (swap12Val_downInterp 0 x).symm
  change downInterp (eightFourSubalg 0) (swap12Val x) =
    swap12Val (downInterp (eightFourSubalg 0) x) at h
  rw [h]
  have hmem := (mem_eightFourSubalg_iff).mp (downInterp_mem (eightFourSubalg 0) x)
  rcases hmem with h0 | h1 | ⟨b, hb⟩ <;> [rw [h0]; rw [h1]; rw [hb]] <;> rfl

private lemma swap12Val_mem_designated_iff (x : EightFourVal) :
    swap12Val x ∈ eightFourDesignated ↔ x ∈ eightFourDesignated := by
  rcases x with _ | _ | ⟨i, b⟩
  · simp [swap12Val]
  · simp [swap12Val]
  · simp only [swap12Val, mem_eightFourDesignated_iff, EightFourVal.mid.injEq, reduceCtorEq,
      false_or]
    exact ⟨fun ⟨_, _, hb⟩ ↦ ⟨i, rfl, hb⟩, fun ⟨_, _, hb⟩ ↦ ⟨swap12Idx i, rfl, hb⟩⟩

private def soobIsUpper (w : Fin 7) : Bool :=
  w == 1 || w == 2 || w == 3

private def soobTransportVal {Var : Type u} (v : Fin 7 → Var → EightFourVal)
    (w : Fin 7) (p : Var) : EightFourVal :=
  if soobIsUpper w then swap12Val (v w p) else v w p

private lemma soobTransportVal_invol {Var : Type u} (v : Fin 7 → Var → EightFourVal) :
    soobTransportVal (soobTransportVal v) = v := by
  funext w p
  simp only [soobTransportVal]
  split_ifs
  · exact swap12Val_invol (v w p)
  · rfl

private lemma soobLatIdx_upper (w : Fin 7) (hw : soobIsUpper w = true) :
    soobLatIdxFPrime w = swap12Idx (soobLatIdxF w) := by
  fin_cases w <;> simp_all [soobIsUpper, soobLatIdxF, soobLatIdxFPrime, swap12Idx]

private lemma soobLatIdx_not_upper (w : Fin 7) (hw : ¬ soobIsUpper w = true) :
    soobLatIdxFPrime w = soobLatIdxF w := by
  fin_cases w <;> simp_all [soobIsUpper, soobLatIdxF, soobLatIdxFPrime]

private lemma soobTransportVal_mem_FPrime {Var : Type u} {v : Fin 7 → Var → EightFourVal}
    (hv : ∀ w p, v w p ∈ soobFrameF.lat w) (w : Fin 7) (p : Var) :
    soobTransportVal v w p ∈ soobFrameFPrime.lat w := by
  simp only [soobTransportVal]
  split_ifs with hw
  · change swap12Val (v w p) ∈ eightFourSubalg (soobLatIdxFPrime w)
    rw [soobLatIdx_upper w hw, swap12Val_mem_subalg_iff]; exact hv w p
  · change v w p ∈ eightFourSubalg (soobLatIdxFPrime w)
    rw [soobLatIdx_not_upper w hw]; exact hv w p

private lemma soobTransportVal_mem_F {Var : Type u} {v' : Fin 7 → Var → EightFourVal}
    (hv' : ∀ w p, v' w p ∈ soobFrameFPrime.lat w) (w : Fin 7) (p : Var) :
    soobTransportVal v' w p ∈ soobFrameF.lat w := by
  simp only [soobTransportVal]
  split_ifs with hw
  · change swap12Val (v' w p) ∈ eightFourSubalg (soobLatIdxF w)
    have hidx : soobLatIdxF w = swap12Idx (soobLatIdxFPrime w) := by
      rw [soobLatIdx_upper w hw, swap12Idx_invol]
    rw [hidx, swap12Val_mem_subalg_iff]; exact hv' w p
  · change v' w p ∈ eightFourSubalg (soobLatIdxF w)
    rw [← soobLatIdx_not_upper w hw]; exact hv' w p

private lemma evalModalBall_soobTransport {Var : Type u} (v : Fin 7 → Var → EightFourVal)
    (hv : ∀ w p, v w p ∈ soobFrameF.lat w) (φ : ModalBallFormula Var) (w : Fin 7) :
    (MLModel.mk soobFrameFPrime (soobTransportVal v)
        (soobTransportVal_mem_FPrime hv)).evalModalBall w φ =
      if soobIsUpper w then swap12Val ((MLModel.mk soobFrameF v hv).evalModalBall w φ)
      else (MLModel.mk soobFrameF v hv).evalModalBall w φ := by
  let M : FourEightModel (Fin 7) Var := MLModel.mk soobFrameF v hv
  let M' : FourEightModel (Fin 7) Var :=
    MLModel.mk soobFrameFPrime (soobTransportVal v) (soobTransportVal_mem_FPrime hv)
  change M'.evalModalBall w φ =
    if soobIsUpper w then swap12Val (M.evalModalBall w φ) else M.evalModalBall w φ
  induction φ generalizing w with
  | var p => simp [M, M', soobTransportVal]
  | neg α ih =>
    rw [FourEightModel.evalModalBall_neg_eq, FourEightModel.evalModalBall_neg_eq, ih w]
    split_ifs
    · exact (swap12Val_compl _).symm
    · rfl
  | ball α ih =>
    rw [MLModel.evalModalBall_ball, MLModel.evalModalBall_ball, ih w]
    split_ifs
    · exact (swap12Val_latticeBallOp _).symm
    · rfl
  | and α β ih₁ ih₂ =>
    rw [FourEightModel.evalModalBall_and_eq, FourEightModel.evalModalBall_and_eq, ih₁ w, ih₂ w]
    split_ifs
    · exact (swap12Val_inf _ _).symm
    · rfl
  | or α β ih₁ ih₂ =>
    rw [FourEightModel.evalModalBall_or_eq, FourEightModel.evalModalBall_or_eq, ih₁ w, ih₂ w]
    split_ifs
    · exact (swap12Val_sup _ _).symm
    · rfl
  | box α ih =>
    rw [MLModel.evalModalBall_box, MLModel.evalModalBall_box]
    by_cases hw : soobIsUpper w = true
    · simp only [hw, ↓reduceIte, swap12Val_sInf, Set.image_image]
      refine congrArg sInf (Set.image_congr fun u hwu ↦ ?_)
      have hu : soobIsUpper u = true := by
        change (w, u) ∈ soobRel at hwu; fin_cases w <;> fin_cases u <;> simp_all [soobIsUpper]
      rw [ih u]; simp only [hu, ↓reduceIte]
      change downInterp (eightFourSubalg (soobLatIdxFPrime w)) (swap12Val (M.evalModalBall u α)) =
        swap12Val (downInterp (eightFourSubalg (soobLatIdxF w)) (M.evalModalBall u α))
      rw [soobLatIdx_upper w hw]; exact (swap12Val_downInterp (soobLatIdxF w) _).symm
    · rw [Bool.eq_false_iff.mpr hw]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine congrArg sInf (Set.image_congr fun u hwu ↦ ?_)
      rw [ih u]
      by_cases hw0 : w = 0
      · subst hw0
        change downInterp (eightFourSubalg 0) _ = downInterp (eightFourSubalg 0) _
        split_ifs
        · exact downInterp_subalg0_swap12Val _
        · rfl
      · have hu : ¬ soobIsUpper u = true := by
          change (w, u) ∈ soobRel at hwu; fin_cases w <;> fin_cases u <;> simp_all [soobIsUpper]
        rw [Bool.eq_false_iff.mpr hu]
        simp only [Bool.false_eq_true, ↓reduceIte]
        change downInterp (eightFourSubalg (soobLatIdxFPrime w)) _ =
          downInterp (eightFourSubalg (soobLatIdxF w)) _
        rw [soobLatIdx_not_upper w hw]

private lemma evalModalBall_mk_congr {W : Type w} {Var : Type u} (F : FourEightFrame W)
    {v₁ v₂ : W → Var → EightFourVal} (h : v₁ = v₂)
    (hv₁ : ∀ x p, v₁ x p ∈ F.lat x) (hv₂ : ∀ x p, v₂ x p ∈ F.lat x)
    (w : W) (φ : ModalBallFormula Var) :
    (MLModel.mk F v₁ hv₁).evalModalBall w φ = (MLModel.mk F v₂ hv₂).evalModalBall w φ := by
  subst h; rfl

/-- The seven-world $(8\text{-}4)$-frames `soobFrameF` and `soobFrameFPrime` validate exactly the
same $\mathcal{L}^{\Box,\circ}$-formulas. -/
theorem validFourEight_soobFrameF_iff {Var : Type u} (φ : ModalBallFormula Var) :
    soobFrameF.ValidFourEight φ ↔ soobFrameFPrime.ValidFourEight φ := by
  simp only [validFourEight_iff]
  refine ⟨fun hF v' hv' w ↦ ?_, fun hF' v hv w ↦ ?_⟩
  · let v := soobTransportVal v'
    have hv : ∀ x p, v x p ∈ soobFrameF.lat x := soobTransportVal_mem_F hv'
    have htrans := evalModalBall_soobTransport v hv φ w
    have hM' := evalModalBall_mk_congr soobFrameFPrime (soobTransportVal_invol v')
      (soobTransportVal_mem_FPrime hv) hv' w φ
    rw [← hM', htrans]
    split_ifs
    · exact (swap12Val_mem_designated_iff _).mpr (hF v hv w)
    · exact hF v hv w
  · have htrans := evalModalBall_soobTransport v hv φ w
    have hmem := hF' (soobTransportVal v) (soobTransportVal_mem_FPrime hv) w
    rw [htrans] at hmem
    split_ifs at hmem
    · exact (swap12Val_mem_designated_iff _).mp hmem
    · exact hmem

/-- No set of $\mathcal{L}^{\Box,\circ}$-formulas characterizes `MLFrame.IsSuperOutOfBubble`
across seven-world $(8\text{-}4)$-frames. -/
theorem not_exists_set_char_isSuperOutOfBubble (Var : Type u) :
    ¬ ∃ Θ : Set (ModalBallFormula Var),
      ∀ F : FourEightFrame (Fin 7), (∀ θ ∈ Θ, F.ValidFourEight θ) ↔ F.IsSuperOutOfBubble := by
  rintro ⟨Θ, hΘ⟩
  have hF : ∀ θ ∈ Θ, soobFrameF.ValidFourEight θ :=
    (hΘ soobFrameF).mpr isSuperOutOfBubble_soobFrameF
  have hF' : ∀ θ ∈ Θ, soobFrameFPrime.ValidFourEight θ :=
    fun θ hθ ↦ (validFourEight_soobFrameF_iff θ).mp (hF θ hθ)
  exact not_isSuperOutOfBubble_soobFrameFPrime ((hΘ soobFrameFPrime).mp hF')

/-- No single $\mathcal{L}^{\Box,\circ}$-formula characterizes `MLFrame.IsSuperOutOfBubble`
across seven-world $(8\text{-}4)$-frames. -/
theorem not_exists_formula_char_isSuperOutOfBubble (Var : Type u) :
    ¬ ∃ θ : ModalBallFormula Var,
      ∀ F : FourEightFrame (Fin 7), F.ValidFourEight θ ↔ F.IsSuperOutOfBubble := by
  rintro ⟨θ, hθ⟩
  refine not_exists_set_char_isSuperOutOfBubble Var ⟨{θ}, fun F ↦ ?_⟩
  simp [hθ F]

/-! ### Exact characterization of `IsSuperOutOfBubble ∧ rel.IsEuclidean` -/

/-- Explicit $\mathcal{L}^{\Box,\circ}$-formula
$(\Diamond \circ r \to \Box \Diamond \circ r) \land
  (\Diamond \top_p \to \neg \Box ((q \land \neg \circ q) \lor \neg \circ \Box p))$
characterizing $(8\text{-}4)$-frames that are both super out of the bubble and Euclidean when
$p \neq q$. -/
def soobEuclideanFormula {Var : Type u} (r p q : Var) : ModalBallFormula Var :=
  (((ModalBallFormula.var r).ball.dia).imp ((ModalBallFormula.var r).ball.dia.box)).and
    ((ModalBallFormula.verum p).dia.imp
      (((ModalBallFormula.var q).and (ModalBallFormula.var q).ball.neg).or
        (ModalBallFormula.var p).box.ball.neg).box.neg)

private lemma evalModalBall_ball_dia_eq_top_or_bot {W : Type w} {Var : Type u}
    (M : FourEightModel W Var) (w : W) (ψ : ModalBallFormula Var) :
    (M.evalModalBall w ψ.ball.dia = .top ↔
      ∃ u : W, (w, u) ∈ M.rel ∧ M.evalModalBall u ψ.ball = .top) ∧
    (M.evalModalBall w ψ.ball.dia = .top ∨ M.evalModalBall w ψ.ball.dia = .bot) := by
  rw [FourEightModel.evalModalBall_dia_eq, MLModel.evalModalBall_box]
  by_cases hex : ∃ u : W, (w, u) ∈ M.rel ∧ M.evalModalBall u ψ.ball = .top
  · obtain ⟨u, hwu, hutop⟩ := hex
    have hbot : sInf ((fun u ↦ downInterp (M.lat w) (M.evalModalBall u ψ.ball.neg)) ''
        {u : W | (w, u) ∈ M.rel}) = .bot := by
      rw [← EightFourVal.bot_def, ← le_bot_iff]
      refine sInf_le ⟨u, hwu, ?_⟩
      dsimp only
      rw [FourEightModel.evalModalBall_neg_eq, hutop, EightFourVal.compl_top,
        ← EightFourVal.bot_def, downInterp_bot]
    rw [hbot, EightFourVal.compl_bot]
    exact ⟨⟨fun _ ↦ ⟨u, hwu, hutop⟩, fun _ ↦ rfl⟩, Or.inl rfl⟩
  · push Not at hex
    have htop : sInf ((fun u ↦ downInterp (M.lat w) (M.evalModalBall u ψ.ball.neg)) ''
        {u : W | (w, u) ∈ M.rel}) = .top := by
      rw [← EightFourVal.top_def, ← top_le_iff]
      refine le_sInf ?_
      rintro _ ⟨u, hwu, rfl⟩
      dsimp only
      rcases latticeBallOp_eq_top_or_bot (M.evalModalBall u ψ) with ht | hb
      · rw [EightFourVal.top_def] at ht
        exact absurd (by rw [MLModel.evalModalBall_ball]; exact ht) (hex u hwu)
      · rw [FourEightModel.evalModalBall_neg_eq, MLModel.evalModalBall_ball, hb,
          EightFourVal.bot_def, EightFourVal.compl_bot, ← EightFourVal.top_def, downInterp_top]
    rw [htop, EightFourVal.compl_top]
    have hbt : EightFourVal.bot ≠ .top := fun h ↦ by cases h
    exact ⟨⟨fun h ↦ absurd h hbt, fun ⟨u, hwu, hutop⟩ ↦ absurd hutop (hex u hwu)⟩, Or.inr rfl⟩

private lemma evalModalBall_verum_dia_mem_designated_iff {W : Type w} {Var : Type u}
    (M : FourEightModel W Var) (w : W) (p : Var) :
    M.evalModalBall w (ModalBallFormula.verum p).dia ∈ eightFourDesignated ↔
      ∃ u : W, (w, u) ∈ M.rel := by
  rw [FourEightModel.evalModalBall_dia_eq,
    compl_mem_designated_iff_of_mem_subalg (evalModalBall_mem_latIdx M w _),
    MLModel.evalModalBall_box, ← M.toMLFrame.eightFourSubalg_latIdx w,
    sInf_downInterp_mem_designated_iff]
  refine ⟨fun h ↦ ?_, fun ⟨u, hwu⟩ hall ↦ ?_⟩
  · by_contra hno
    push Not at hno
    exact h fun u hwu ↦ absurd hwu (hno u)
  · have hu := hall u hwu
    rw [FourEightModel.evalModalBall_neg_eq, FourEightModel.evalModalBall_verum,
      EightFourVal.top_def, EightFourVal.compl_top, ← EightFourVal.bot_def, downInterp_bot,
      EightFourVal.bot_def] at hu
    simp at hu

private lemma validFourEight_ball_five_iff {W : Type w} {Var : Type u}
    (F : FourEightFrame W) (r : Var) :
    F.ValidFourEight
      (((ModalBallFormula.var r).ball.dia).imp ((ModalBallFormula.var r).ball.dia.box)) ↔
      F.rel.IsEuclidean := by
  rw [validFourEight_iff, SetRel.isEuclidean_iff]
  refine ⟨fun hvalid w u' u hwu' hwu ↦ ?_, fun hEuc v hv w ↦ ?_⟩
  · classical
    let v : W → Var → EightFourVal :=
      fun x _ ↦ if x = u then .top else .mid (F.latIdx x) true
    have hv : ∀ x q, v x q ∈ F.lat x := fun x _ ↦ by
      rw [← F.eightFourSubalg_latIdx x, mem_eightFourSubalg_iff]
      simp only [v]; split_ifs
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨true, rfl⟩)
    let M : FourEightModel W Var := MLModel.mk F v hv
    have hw := hvalid v hv w
    change M.evalModalBall w _ ∈ eightFourDesignated at hw
    rw [FourEightModel.evalModalBall_imp_eq] at hw
    have himp := (imp_mem_designated_iff_of_mem_subalg
      (evalModalBall_mem_latIdx M w _) (evalModalBall_mem_latIdx M w _)).mp hw
    have hdia_top : M.evalModalBall w (ModalBallFormula.var r).ball.dia = .top := by
      refine (evalModalBall_ball_dia_eq_top_or_bot M w (.var r)).1.mpr ⟨u, hwu, ?_⟩
      simp [M, v]
    have hbox_des : M.evalModalBall w (ModalBallFormula.var r).ball.dia.box ∈
        eightFourDesignated :=
      himp (by rw [hdia_top]; exact mem_eightFourDesignated_iff.mpr (Or.inl rfl))
    rw [MLModel.evalModalBall_box, ← F.eightFourSubalg_latIdx w,
      sInf_downInterp_mem_designated_iff] at hbox_des
    have hu'_des := hbox_des u' hwu'
    rcases (evalModalBall_ball_dia_eq_top_or_bot M u' (.var r)).2 with htop' | hbot'
    · obtain ⟨z, hu'z, hztop⟩ :=
        (evalModalBall_ball_dia_eq_top_or_bot M u' (.var r)).1.mp htop'
      simp only [M, v, MLModel.evalModalBall_ball, MLModel.evalModalBall_var] at hztop
      by_cases hzu : z = u
      · subst hzu; exact hu'z
      · simp [hzu] at hztop
    · rw [hbot', ← EightFourVal.bot_def, downInterp_bot, EightFourVal.bot_def] at hu'_des
      simp at hu'_des
  · let M : FourEightModel W Var := MLModel.mk F v hv
    change M.evalModalBall w _ ∈ eightFourDesignated
    rw [FourEightModel.evalModalBall_imp_eq, imp_mem_designated_iff_of_mem_subalg
      (evalModalBall_mem_latIdx M w _) (evalModalBall_mem_latIdx M w _)]
    intro hdia
    rcases (evalModalBall_ball_dia_eq_top_or_bot M w (.var r)).2 with htop | hbot
    · obtain ⟨u, hwu, hutop⟩ :=
        (evalModalBall_ball_dia_eq_top_or_bot M w (.var r)).1.mp htop
      rw [MLModel.evalModalBall_box, ← F.eightFourSubalg_latIdx w,
        sInf_downInterp_mem_designated_iff]
      intro u' hwu'
      have hu'top : M.evalModalBall u' (ModalBallFormula.var r).ball.dia = .top :=
        (evalModalBall_ball_dia_eq_top_or_bot M u' (.var r)).1.mpr ⟨u, hEuc hwu' hwu, hutop⟩
      rw [hu'top, ← EightFourVal.top_def, downInterp_top, EightFourVal.top_def]
      exact mem_eightFourDesignated_iff.mpr (Or.inl rfl)
    · rw [hbot] at hdia; simp at hdia

private lemma eval_q_and_not_ball_ne_top (x : EightFourVal) :
    x ⊓ (latticeBallOp x)ᶜ ≠ .top := by
  rcases x with _ | _ | ⟨j, b⟩ <;> simp

private lemma box_ne_top_ne_bot_of_or_eq_top {W : Type w} {Var : Type u}
    (M : FourEightModel W Var) (u : W) (p q : Var)
    (h : M.evalModalBall u
      (((ModalBallFormula.var q).and (ModalBallFormula.var q).ball.neg).or
        (ModalBallFormula.var p).box.ball.neg) = .top) :
    M.evalModalBall u (ModalBallFormula.var p).box ≠ .top ∧
      M.evalModalBall u (ModalBallFormula.var p).box ≠ .bot := by
  simp only [FourEightModel.evalModalBall_or_eq, FourEightModel.evalModalBall_and_eq,
    FourEightModel.evalModalBall_neg_eq, MLModel.evalModalBall_ball,
    MLModel.evalModalBall_var] at h
  rcases latticeBallOp_eq_top_or_bot (M.evalModalBall u (ModalBallFormula.var p).box) with ht | hb
  · rw [ht, EightFourVal.top_def, EightFourVal.compl_top, EightFourVal.sup_bot] at h
    exact absurd h (eval_q_and_not_ball_ne_top _)
  · refine ⟨fun htop ↦ ?_, fun hbot ↦ ?_⟩
    · rw [htop, latticeBallOp_eightFour_top, EightFourVal.bot_def] at hb; cases hb
    · rw [hbot, latticeBallOp_eightFour_bot, EightFourVal.bot_def] at hb; cases hb

private lemma eq_top_of_downInterp_mem_designated_ne {i j : Fin 3} {y : EightFourVal}
    (hji : j ≠ i) (hy : y ∈ eightFourSubalg j)
    (hd : downInterp (eightFourSubalg i) y ∈ eightFourDesignated) : y = .top := by
  rcases (downInterp_mem_designated_iff i y).mp hd with htop | hmid
  · exact htop
  · rw [hmid, mem_eightFourSubalg_iff] at hy
    rcases hy with hc | hc | ⟨_, hc⟩
    · cases hc
    · cases hc
    · injection hc with hij _; exact absurd hij.symm hji

private lemma soob_of_validFourEight_given_euclidean {W : Type w} {Var : Type u}
    {F : FourEightFrame W} (hEuc : F.rel.IsEuclidean) {p q : Var} (hpq : p ≠ q)
    (hvalid : F.ValidFourEight
      ((ModalBallFormula.verum p).dia.imp
        (((ModalBallFormula.var q).and (ModalBallFormula.var q).ball.neg).or
          (ModalBallFormula.var p).box.ball.neg).box.neg)) :
    F.IsSuperOutOfBubble := by
  let γ : ModalBallFormula Var :=
    ((ModalBallFormula.var q).and (ModalBallFormula.var q).ball.neg).or
      (ModalBallFormula.var p).box.ball.neg
  rw [validFourEight_iff] at hvalid
  rw [MLFrame.isSuperOutOfBubble_iff_forall_succ_three_subalgs]
  intro w ⟨u₀, hwu₀⟩ j_miss hj_miss
  classical
  by_contra hnone
  push Not at hnone
  obtain ⟨j_other, -, -, hthree⟩ := fin3_exists_third hj_miss
  let v : W → Var → EightFourVal := fun x t ↦
    if t = q then (if F.latIdx x = F.latIdx w then .mid (F.latIdx w) true else .top)
    else if t = p then (if F.latIdx x = j_other then .mid j_other true else .top)
    else .top
  have hv : ∀ x t, v x t ∈ F.lat x := fun x t ↦ by
    rw [← F.eightFourSubalg_latIdx x, mem_eightFourSubalg_iff]
    simp only [v]; split_ifs with _ hxi _ hxj
    · rw [hxi]; exact Or.inr (Or.inr ⟨true, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · rw [hxj]; exact Or.inr (Or.inr ⟨true, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
  let M : FourEightModel W Var := MLModel.mk F v hv
  have hw := hvalid v hv w
  change M.evalModalBall w ((ModalBallFormula.verum p).dia.imp γ.box.neg) ∈
    eightFourDesignated at hw
  have hb := evalModalBall_mem_latIdx M w γ.box
  rw [FourEightModel.evalModalBall_imp_eq, FourEightModel.evalModalBall_neg_eq,
    imp_mem_designated_iff_of_mem_subalg (evalModalBall_mem_latIdx M w _)
      (compl_mem_eightFourSubalg hb),
    compl_mem_designated_iff_of_mem_subalg hb] at hw
  apply hw ((evalModalBall_verum_dia_mem_designated_iff M w p).mpr ⟨u₀, hwu₀⟩)
  rw [MLModel.evalModalBall_box, ← F.eightFourSubalg_latIdx w,
    sInf_downInterp_mem_designated_iff]
  intro u hwu
  rcases hthree (F.latIdx u) (hnone u hwu) with hui | hujo
  · have hmem_u : M.evalModalBall u γ ∈ eightFourSubalg (F.latIdx w) := by
      rw [← hui]; exact evalModalBall_mem_latIdx M u γ
    rw [downInterp_eq_self hmem_u, mem_designated_iff_of_mem_subalg hmem_u]
    have hle : EightFourVal.mid (F.latIdx w) true ≤ M.evalModalBall u γ := by
      simp only [γ, FourEightModel.evalModalBall_or_eq, FourEightModel.evalModalBall_and_eq,
        FourEightModel.evalModalBall_neg_eq, MLModel.evalModalBall_ball,
        MLModel.evalModalBall_var]
      have hvq : M.val u q = .mid (F.latIdx w) true := by simp [M, v, hui]
      rw [hvq, latticeBallOp_eightFour_mid, EightFourVal.compl_bot, EightFourVal.inf_top]
      exact le_sup_left
    rcases (EightFourVal.le_iff _ _).mp hle with hc | ht | hm
    · cases hc
    · exact Or.inl ht
    · exact Or.inr hm.symm
  · have huu : (u, u) ∈ F.rel := hEuc hwu hwu
    have hbox_u : M.evalModalBall u (ModalBallFormula.var p).box = .mid j_other true := by
      rw [MLModel.evalModalBall_box, ← F.eightFourSubalg_latIdx u, hujo]
      apply le_antisymm
      · refine sInf_le ⟨u, huu, ?_⟩
        dsimp only
        have hvp : M.val u p = .mid j_other true := by simp [M, v, hpq, hujo]
        rw [MLModel.evalModalBall_var, hvp, downInterp_eightFourSubalg_mid]
        simp only [↓reduceIte]
      · refine le_sInf ?_
        rintro _ ⟨y, -, rfl⟩
        dsimp only
        have hvpy : M.val y p = if F.latIdx y = j_other then .mid j_other true else .top := by
          simp [M, v, hpq]
        rw [MLModel.evalModalBall_var, hvpy]
        split_ifs
        · rw [downInterp_eightFourSubalg_mid]; simp only [↓reduceIte]; exact le_rfl
        · rw [← EightFourVal.top_def, downInterp_top, EightFourVal.top_def]
          exact EightFourVal.le_top_eq _
    have hγ_top : M.evalModalBall u γ = .top := by
      simp only [γ, FourEightModel.evalModalBall_or_eq, FourEightModel.evalModalBall_neg_eq,
        MLModel.evalModalBall_ball, hbox_u, latticeBallOp_eightFour_mid, EightFourVal.compl_bot,
        EightFourVal.sup_top]
    rw [hγ_top, ← EightFourVal.top_def, downInterp_top, EightFourVal.top_def]
    exact mem_eightFourDesignated_iff.mpr (Or.inl rfl)

private lemma validFourEight_of_soob_given_euclidean {W : Type w} {Var : Type u}
    {F : FourEightFrame W} (hEuc : F.rel.IsEuclidean) (p q : Var) (hsoob : F.IsSuperOutOfBubble) :
    F.ValidFourEight
      ((ModalBallFormula.verum p).dia.imp
        (((ModalBallFormula.var q).and (ModalBallFormula.var q).ball.neg).or
          (ModalBallFormula.var p).box.ball.neg).box.neg) := by
  let γ : ModalBallFormula Var :=
    ((ModalBallFormula.var q).and (ModalBallFormula.var q).ball.neg).or
      (ModalBallFormula.var p).box.ball.neg
  rw [MLFrame.isSuperOutOfBubble_iff_forall_succ_three_subalgs] at hsoob
  rw [validFourEight_iff]
  intro v hv w
  let M : FourEightModel W Var := MLModel.mk F v hv
  let i : Fin 3 := F.latIdx w
  change M.evalModalBall w ((ModalBallFormula.verum p).dia.imp γ.box.neg) ∈ eightFourDesignated
  have hb : M.evalModalBall w γ.box ∈ eightFourSubalg i := evalModalBall_mem_latIdx M w _
  rw [FourEightModel.evalModalBall_imp_eq, FourEightModel.evalModalBall_neg_eq,
    imp_mem_designated_iff_of_mem_subalg (evalModalBall_mem_latIdx M w _)
      (compl_mem_eightFourSubalg hb),
    compl_mem_designated_iff_of_mem_subalg hb]
  intro hdia hbox
  have hex : ∃ u₀ : W, (w, u₀) ∈ F.rel :=
    (evalModalBall_verum_dia_mem_designated_iff M w p).mp hdia
  obtain ⟨u₁, hwu₁, hlat₁⟩ := hsoob w hex (i + 1) (fin3_ne_add_one i)
  obtain ⟨u₂, hwu₂, hlat₂⟩ := hsoob w hex (i + 2) (fin3_ne_add_two i)
  have hu₁₂ : (u₁, u₂) ∈ F.rel := hEuc hwu₁ hwu₂
  rw [MLModel.evalModalBall_box, ← F.eightFourSubalg_latIdx w,
    sInf_downInterp_mem_designated_iff] at hbox
  have hγ₁ : M.evalModalBall u₁ γ = .top :=
    eq_top_of_downInterp_mem_designated_ne (fin3_ne_add_one i)
      (hlat₁ ▸ evalModalBall_mem_latIdx M u₁ γ) (hbox u₁ hwu₁)
  have hγ₂ : M.evalModalBall u₂ γ = .top :=
    eq_top_of_downInterp_mem_designated_ne (fin3_ne_add_two i)
      (hlat₂ ▸ evalModalBall_mem_latIdx M u₂ γ) (hbox u₂ hwu₂)
  obtain ⟨hbox₁_ntop, hbox₁_nbot⟩ := box_ne_top_ne_bot_of_or_eq_top M u₁ p q hγ₁
  obtain ⟨-, hbox₂_nbot⟩ := box_ne_top_ne_bot_of_or_eq_top M u₂ p q hγ₂
  have hex_x : ∃ x : W, (u₁, x) ∈ F.rel ∧
      downInterp (eightFourSubalg (i + 1)) (M.val x p) ≠ .top := by
    by_contra hall
    push Not at hall
    apply hbox₁_ntop
    rw [MLModel.evalModalBall_box, ← F.eightFourSubalg_latIdx u₁, hlat₁,
      ← EightFourVal.top_def, ← top_le_iff]
    refine le_sInf ?_; rintro _ ⟨x, hu₁x, rfl⟩; dsimp only
    rw [MLModel.evalModalBall_var, hall x hu₁x, EightFourVal.top_def]
  obtain ⟨x, hu₁x, hx_ntop⟩ := hex_x
  have hx_nbot : downInterp (eightFourSubalg (i + 1)) (M.val x p) ≠ .bot := by
    intro hx_bot
    apply hbox₁_nbot
    rw [MLModel.evalModalBall_box, ← F.eightFourSubalg_latIdx u₁, hlat₁,
      ← EightFourVal.bot_def, ← le_bot_iff]
    refine sInf_le ⟨x, hu₁x, ?_⟩; dsimp only
    rw [MLModel.evalModalBall_var, hx_bot, EightFourVal.bot_def]
  have hx_mem₁ : M.val x p ∈ eightFourSubalg (i + 1) := by
    by_contra hnot; exact hx_nbot (downInterp_eightFourSubalg_of_notMem hnot)
  rw [downInterp_eq_self hx_mem₁] at hx_ntop hx_nbot
  rw [mem_eightFourSubalg_iff] at hx_mem₁
  rcases hx_mem₁ with hbot | htop | ⟨b, hx_mid⟩
  · exact absurd hbot hx_nbot
  · exact absurd htop hx_ntop
  · have hu₂x : (u₂, x) ∈ F.rel := hEuc hu₁₂ hu₁x
    apply hbox₂_nbot
    rw [MLModel.evalModalBall_box, ← F.eightFourSubalg_latIdx u₂, hlat₂,
      ← EightFourVal.bot_def, ← le_bot_iff]
    refine sInf_le ⟨x, hu₂x, ?_⟩; dsimp only
    rw [MLModel.evalModalBall_var, hx_mid, downInterp_eightFourSubalg_mid]
    split_ifs with hj₁₂
    · exact absurd hj₁₂ (fin3_add_one_ne_add_two i)
    · rw [EightFourVal.bot_def]

private lemma validFourEight_soob_given_euclidean_iff {W : Type w} {Var : Type u}
    {F : FourEightFrame W} (hEuc : F.rel.IsEuclidean) {p q : Var} (hpq : p ≠ q) :
    F.ValidFourEight
      ((ModalBallFormula.verum p).dia.imp
        (((ModalBallFormula.var q).and (ModalBallFormula.var q).ball.neg).or
          (ModalBallFormula.var p).box.ball.neg).box.neg) ↔
      F.IsSuperOutOfBubble :=
  ⟨soob_of_validFourEight_given_euclidean hEuc hpq,
    validFourEight_of_soob_given_euclidean hEuc p q⟩

/-- Exact frame characterization: for any variable $r$ and distinct variables $p \neq q$, a
`FourEightFrame` validates `soobEuclideanFormula r p q` if and only if it is both super out of the
bubble and Euclidean. -/
theorem validFourEight_soobEuclideanFormula_iff {W : Type w} {Var : Type u}
    (F : FourEightFrame W) (r : Var) {p q : Var} (hpq : p ≠ q) :
    F.ValidFourEight (soobEuclideanFormula r p q) ↔
      F.IsSuperOutOfBubble ∧ F.rel.IsEuclidean := by
  rw [soobEuclideanFormula, validFourEight_and_iff, validFourEight_ball_five_iff]
  refine ⟨fun ⟨hEuc, hβ⟩ ↦ ⟨(validFourEight_soob_given_euclidean_iff hEuc hpq).mp hβ, hEuc⟩,
    fun ⟨hsoob, hEuc⟩ ↦ ⟨hEuc, (validFourEight_soob_given_euclidean_iff hEuc hpq).mpr hsoob⟩⟩

/-- Symmetric equivalence characterizing `F.IsSuperOutOfBubble ∧ F.rel.IsEuclidean` via frame
validity of `soobEuclideanFormula r p q`. -/
theorem soob_and_isEuclidean_iff_validFourEight {W : Type w} {Var : Type u}
    (F : FourEightFrame W) (r : Var) {p q : Var} (hpq : p ≠ q) :
    (F.IsSuperOutOfBubble ∧ F.rel.IsEuclidean) ↔
      F.ValidFourEight (soobEuclideanFormula r p q) := by
  exact (validFourEight_soobEuclideanFormula_iff F r hpq).symm

/-- On `ModalBallFormula ℕ`, there exists an explicit single formula characterizing all
super out-of-the-bubble Euclidean $(8\text{-}4)$-frames, witnessed both by a non-trivial positive
three-world frame and by a Euclidean three-world frame failing `IsSuperOutOfBubble`. -/
theorem exists_formula_char_soob_and_isEuclidean :
    (∃ θ : ModalBallFormula ℕ,
      ∀ (W : Type w) (F : FourEightFrame W),
        F.ValidFourEight θ ↔ F.IsSuperOutOfBubble ∧ F.rel.IsEuclidean) ∧
    (∃ Fpos : FourEightFrame (Fin 3),
      Fpos.IsSuperOutOfBubble ∧ Fpos.rel.IsEuclidean ∧ Fpos.rel.Nonempty) ∧
    (∃ Fneg : FourEightFrame (Fin 3),
      ¬ Fneg.IsSuperOutOfBubble ∧ Fneg.rel.IsEuclidean ∧ Fneg.rel.Nonempty) := by
  refine ⟨⟨soobEuclideanFormula 0 1 2, fun W F ↦
      validFourEight_soobEuclideanFormula_iff F 0 (by decide)⟩, ?_, ?_⟩
  · let Fpos : FourEightFrame (Fin 3) :=
      { nonempty_worlds := ⟨0⟩
        rel := Set.univ
        lat := eightFourSubalg
        lat_mem := fun i ↦ mem_eightFourLAT_iff.mpr ⟨i, rfl⟩ }
    refine ⟨Fpos, ?_, fun _ _ _ _ _ ↦ trivial, ⟨(0, 1), trivial⟩⟩
    rw [MLFrame.isSuperOutOfBubble_iff_forall_succ_three_subalgs]
    intro w _ j _
    exact ⟨j, trivial, (MLFrame.latIdx_eq_iff Fpos j j).mpr rfl⟩
  · let Fneg : FourEightFrame (Fin 3) :=
      { nonempty_worlds := ⟨0⟩
        rel := Set.univ
        lat := fun _ ↦ eightFourSubalg 0
        lat_mem := fun _ ↦ mem_eightFourLAT_iff.mpr ⟨0, rfl⟩ }
    refine ⟨Fneg, fun h ↦ ?_, fun _ _ _ _ _ ↦ trivial, ⟨(0, 0), trivial⟩⟩
    obtain ⟨w', -, hne⟩ := h.1 0 ⟨0, trivial⟩
    exact hne rfl

/-! ### Extended modal language with $\blacksquare$ (`eqBox`) and $\boxminus$ (`diffBox`) -/

/-- Formulas of the extended modal consistency language incorporating same-lattice necessity
$\blacksquare$ (`eqBox`) and different-lattice necessity $\boxminus$ (`diffBox`). -/
inductive ExtModalFormula (Var : Type u) : Type u
  /-- Atomic propositional variable. -/
  | var (p : Var) : ExtModalFormula Var
  /-- Classical negation $\neg \varphi$. -/
  | neg (φ : ExtModalFormula Var) : ExtModalFormula Var
  /-- Unrestricted necessity $\Box \varphi$. -/
  | box (φ : ExtModalFormula Var) : ExtModalFormula Var
  /-- Same-lattice necessity $\blacksquare \varphi$. -/
  | eqBox (φ : ExtModalFormula Var) : ExtModalFormula Var
  /-- Different-lattice necessity $\boxminus \varphi$. -/
  | diffBox (φ : ExtModalFormula Var) : ExtModalFormula Var
  /-- Consistency operator $\circ \varphi$. -/
  | ball (φ : ExtModalFormula Var) : ExtModalFormula Var
  /-- Conjunction $\varphi \land \psi$. -/
  | and (φ ψ : ExtModalFormula Var) : ExtModalFormula Var
  /-- Disjunction $\varphi \lor \psi$. -/
  | or (φ ψ : ExtModalFormula Var) : ExtModalFormula Var
  deriving DecidableEq

/-- Inhabitation of `ExtModalFormula Var` when `Var` is inhabited. -/
instance instInhabitedExtModalFormula {Var : Type u} [Inhabited Var] :
    Inhabited (ExtModalFormula Var) :=
  ⟨.var default⟩

namespace ExtModalFormula

variable {Var : Type u}

/-- Material implication $\varphi \to \psi := \neg \varphi \lor \psi$. -/
def imp (φ ψ : ExtModalFormula Var) : ExtModalFormula Var :=
  φ.neg.or ψ

lemma imp_def (φ ψ : ExtModalFormula Var) : φ.imp ψ = φ.neg.or ψ := by rfl

/-- Material biconditional
$\varphi \leftrightarrow \psi := (\varphi \to \psi) \land (\psi \to \varphi)$. -/
def iff (φ ψ : ExtModalFormula Var) : ExtModalFormula Var :=
  (φ.imp ψ).and (ψ.imp φ)

/-- Modal possibility $\Diamond \varphi := \neg \Box \neg \varphi$. -/
def dia (φ : ExtModalFormula Var) : ExtModalFormula Var :=
  φ.neg.box.neg

end ExtModalFormula

section ExtModalSemantics

variable {L : Type v} [CompleteLattice L] [Compl L]
variable {LAT : Set (CompleteSublattice L)} {W : Type w} {Var : Type u}

/-- Recursive evaluation of `ExtModalFormula` in a many-logic modal structure. -/
noncomputable def MLModel.evalExt (M : MLModel LAT W Var) (w : W) : ExtModalFormula Var → L
  | .var p => M.val w p
  | .neg α => downInterp (M.lat w) (M.evalExt w α)ᶜ
  | .box α =>
      sInf ((fun u ↦ downInterp (M.lat w) (M.evalExt u α)) '' {u : W | (w, u) ∈ M.rel})
  | .eqBox α =>
      sInf ((fun u ↦ downInterp (M.lat w) (M.evalExt u α)) ''
        {u : W | (w, u) ∈ M.rel ∧ M.lat u = M.lat w})
  | .diffBox α =>
      sInf ((fun u ↦ downInterp (M.lat w) (M.evalExt u α)) ''
        {u : W | (w, u) ∈ M.rel ∧ M.lat u ≠ M.lat w})
  | .ball α => latticeBallOp (M.evalExt w α)
  | .and α β => downInterp (M.lat w) (M.evalExt w α ⊓ M.evalExt w β)
  | .or α β => downInterp (M.lat w) (M.evalExt w α ⊔ M.evalExt w β)

@[simp, grind =]
theorem MLModel.evalExt_var (M : MLModel LAT W Var) (w : W) (p : Var) :
    M.evalExt w (.var p) = M.val w p := by rfl

@[simp, grind =]
theorem MLModel.evalExt_neg (M : MLModel LAT W Var) (w : W) (α : ExtModalFormula Var) :
    M.evalExt w α.neg = downInterp (M.lat w) (M.evalExt w α)ᶜ := by rfl

@[simp, grind =]
theorem MLModel.evalExt_box (M : MLModel LAT W Var) (w : W) (α : ExtModalFormula Var) :
    M.evalExt w α.box =
      sInf ((fun u ↦ downInterp (M.lat w) (M.evalExt u α)) '' {u : W | (w, u) ∈ M.rel}) := by
  rfl

@[simp, grind =]
theorem MLModel.evalExt_eqBox (M : MLModel LAT W Var) (w : W) (α : ExtModalFormula Var) :
    M.evalExt w α.eqBox =
      sInf ((fun u ↦ downInterp (M.lat w) (M.evalExt u α)) ''
        {u : W | (w, u) ∈ M.rel ∧ M.lat u = M.lat w}) := by
  rfl

@[simp, grind =]
theorem MLModel.evalExt_diffBox (M : MLModel LAT W Var) (w : W) (α : ExtModalFormula Var) :
    M.evalExt w α.diffBox =
      sInf ((fun u ↦ downInterp (M.lat w) (M.evalExt u α)) ''
        {u : W | (w, u) ∈ M.rel ∧ M.lat u ≠ M.lat w}) := by
  rfl

@[simp, grind =]
theorem MLModel.evalExt_ball (M : MLModel LAT W Var) (w : W) (α : ExtModalFormula Var) :
    M.evalExt w α.ball = latticeBallOp (M.evalExt w α) := by rfl

@[simp, grind =]
theorem MLModel.evalExt_and (M : MLModel LAT W Var) (w : W) (α β : ExtModalFormula Var) :
    M.evalExt w (α.and β) = downInterp (M.lat w) (M.evalExt w α ⊓ M.evalExt w β) := by rfl

@[simp, grind =]
theorem MLModel.evalExt_or (M : MLModel LAT W Var) (w : W) (α β : ExtModalFormula Var) :
    M.evalExt w (α.or β) = downInterp (M.lat w) (M.evalExt w α ⊔ M.evalExt w β) := by rfl

/-- Evaluation of `ExtModalFormula` always lands in the world lattice $I(w)$. -/
theorem MLModel.evalExt_mem (M : MLModel LAT W Var) (w : W) (φ : ExtModalFormula Var) :
    M.evalExt w φ ∈ M.lat w := by
  cases φ with
  | var p => simpa using M.val_mem w p
  | neg _ | ball _ | and _ _ | or _ _ => simp
  | box _ | eqBox _ | diffBox _ =>
    refine (M.lat w).sInfClosed ?_
    rintro _ ⟨_, -, rfl⟩
    exact downInterp_mem _ _

/-- Because accessible worlds in `eqBox` share the lattice $I(w)$, `downInterp` acts as the
identity and $v_w(\blacksquare \alpha) = \bigwedge \{v_u(\alpha) \mid (w, u) \in R \land
I(u) = I(w)\}$. -/
theorem MLModel.evalExt_eqBox_eq_sInf (M : MLModel LAT W Var) (w : W) (α : ExtModalFormula Var) :
    M.evalExt w α.eqBox =
      sInf ((fun u ↦ M.evalExt u α) '' {u : W | (w, u) ∈ M.rel ∧ M.lat u = M.lat w}) := by
  rw [MLModel.evalExt_eqBox]
  exact congrArg sInf (Set.image_congr fun u ⟨_, hlat⟩ ↦ by
    rw [← hlat, downInterp_eq_self (M.evalExt_mem u α)])

/-- World satisfaction of `ExtModalFormula` in a general `MLModel`. -/
def MLModel.SatisfiesExt (D : Set L) (M : MLModel LAT W Var) (w : W)
    (φ : ExtModalFormula Var) : Prop :=
  M.evalExt w φ ∈ D ∩ M.lat w

lemma MLModel.satisfiesExt_def (D : Set L) (M : MLModel LAT W Var) (w : W)
    (φ : ExtModalFormula Var) :
    M.SatisfiesExt D w φ = (M.evalExt w φ ∈ D ∩ M.lat w) := by rfl

@[simp, grind =]
theorem MLModel.satisfiesExt_iff {D : Set L} {M : MLModel LAT W Var} {w : W}
    {φ : ExtModalFormula Var} :
    M.SatisfiesExt D w φ ↔ M.evalExt w φ ∈ D := by
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, M.evalExt_mem w φ⟩⟩

/-- Model validity of `ExtModalFormula` in a general `MLModel`. -/
def MLModel.ValidExt (D : Set L) (M : MLModel LAT W Var) (φ : ExtModalFormula Var) : Prop :=
  ∀ w : W, M.SatisfiesExt D w φ

lemma MLModel.validExt_def (D : Set L) (M : MLModel LAT W Var) (φ : ExtModalFormula Var) :
    M.ValidExt D φ = ∀ w : W, M.SatisfiesExt D w φ := by rfl

@[simp, grind =]
theorem MLModel.validExt_iff {D : Set L} {M : MLModel LAT W Var} {φ : ExtModalFormula Var} :
    M.ValidExt D φ ↔ ∀ w : W, M.evalExt w φ ∈ D := by
  simp [MLModel.validExt_def]

/-- Frame validity of `ExtModalFormula` on a general `MLFrame`. -/
def MLFrame.ValidExt (D : Set L) (F : MLFrame LAT W) (φ : ExtModalFormula Var) : Prop :=
  ∀ (v : W → Var → L) (hv : ∀ w p, v w p ∈ F.lat w), (MLModel.mk F v hv).ValidExt D φ

lemma MLFrame.validExt_def (D : Set L) (F : MLFrame LAT W) (φ : ExtModalFormula Var) :
    F.ValidExt D φ = ∀ (v : W → Var → L) (hv : ∀ w p, v w p ∈ F.lat w),
      (MLModel.mk F v hv).ValidExt D φ := by rfl

end ExtModalSemantics

/-- Frame validity of `ExtModalFormula` on a `FourEightFrame`. -/
def MLFrame.ValidExtFourEight {W : Type w} {Var : Type u} (F : FourEightFrame W)
    (φ : ExtModalFormula Var) : Prop :=
  F.ValidExt eightFourDesignated φ

lemma MLFrame.validExtFourEight_def {W : Type w} {Var : Type u} (F : FourEightFrame W)
    (φ : ExtModalFormula Var) :
    F.ValidExtFourEight φ = F.ValidExt eightFourDesignated φ := by rfl

private lemma evalExt_mem_latIdx {W : Type w} {Var : Type u} (M : FourEightModel W Var)
    (w : W) (φ : ExtModalFormula Var) :
    M.evalExt w φ ∈ eightFourSubalg (M.toMLFrame.latIdx w) := by
  rw [M.toMLFrame.eightFourSubalg_latIdx w]
  exact M.evalExt_mem w φ

private lemma evalExt_imp_fourEight {W : Type w} {Var : Type u} (M : FourEightModel W Var)
    (w : W) (α β : ExtModalFormula Var) :
    M.evalExt w (α.imp β) = (M.evalExt w α)ᶜ ⊔ M.evalExt w β := by
  have hc : (M.evalExt w α)ᶜ ∈ M.lat w := by
    rw [← M.toMLFrame.eightFourSubalg_latIdx w]
    exact compl_mem_eightFourSubalg (evalExt_mem_latIdx M w α)
  rw [ExtModalFormula.imp_def, MLModel.evalExt_or, MLModel.evalExt_neg, downInterp_eq_self hc,
    downInterp_eq_self ((M.lat w).supClosed hc (M.evalExt_mem w β))]

/-! ### Transitivity through equality and transitivity through difference -/

section ConditionalTransitivity

variable {L : Type v} [CompleteLattice L] {LAT : Set (CompleteSublattice L)} {W : Type w}

/-- A many-logics modal frame $F$ is *transitive through equality* if whenever
$I(w) = I(u) = I(u')$, $(w, u) \in R$, and $(u, u') \in R$, we have $(w, u') \in R$. -/
def MLFrame.IsTransThroughEq (F : MLFrame LAT W) : Prop :=
  ∀ w u u' : W, F.lat w = F.lat u → F.lat u = F.lat u' →
    (w, u) ∈ F.rel → (u, u') ∈ F.rel → (w, u') ∈ F.rel

lemma MLFrame.isTransThroughEq_def (F : MLFrame LAT W) :
    F.IsTransThroughEq = ∀ w u u' : W, F.lat w = F.lat u → F.lat u = F.lat u' →
      (w, u) ∈ F.rel → (u, u') ∈ F.rel → (w, u') ∈ F.rel := by rfl

@[simp, grind =]
theorem MLFrame.isTransThroughEq_iff {F : MLFrame LAT W} :
    F.IsTransThroughEq ↔ ∀ w u u' : W, F.lat w = F.lat u → F.lat u = F.lat u' →
      (w, u) ∈ F.rel → (u, u') ∈ F.rel → (w, u') ∈ F.rel := by rfl

/-- A many-logics modal frame $F$ is *transitive through difference* if whenever
$I(w) \neq I(u)$, $I(u) = I(u')$, $(w, u) \in R$, and $(u, u') \in R$, we have
$(w, u') \in R$. -/
def MLFrame.IsTransThroughDiff (F : MLFrame LAT W) : Prop :=
  ∀ w u u' : W, F.lat w ≠ F.lat u → F.lat u = F.lat u' →
    (w, u) ∈ F.rel → (u, u') ∈ F.rel → (w, u') ∈ F.rel

lemma MLFrame.isTransThroughDiff_def (F : MLFrame LAT W) :
    F.IsTransThroughDiff = ∀ w u u' : W, F.lat w ≠ F.lat u → F.lat u = F.lat u' →
      (w, u) ∈ F.rel → (u, u') ∈ F.rel → (w, u') ∈ F.rel := by rfl

@[simp, grind =]
theorem MLFrame.isTransThroughDiff_iff {F : MLFrame LAT W} :
    F.IsTransThroughDiff ↔ ∀ w u u' : W, F.lat w ≠ F.lat u → F.lat u = F.lat u' →
      (w, u) ∈ F.rel → (u, u') ∈ F.rel → (w, u') ∈ F.rel := by rfl

end ConditionalTransitivity

/-- A `FourEightFrame` is transitive through equality if and only if it validates every instance
of $\Box \varphi \to \blacksquare \blacksquare \varphi$. -/
theorem isTransThroughEq_iff_forall_validExtFourEight {W : Type w} {Var : Type u} [Nonempty Var]
    (F : FourEightFrame W) :
    F.IsTransThroughEq ↔
      ∀ φ : ExtModalFormula Var, F.ValidExtFourEight (φ.box.imp φ.eqBox.eqBox) := by
  refine ⟨fun htr φ v hv w ↦ ?_, fun hvalid w u u' hlat₁ hlat₂ hwu huu' ↦ ?_⟩
  · let M : FourEightModel W Var := MLModel.mk F v hv
    rw [MLModel.satisfiesExt_iff]
    change M.evalExt w (φ.box.imp φ.eqBox.eqBox) ∈ eightFourDesignated
    rw [evalExt_imp_fourEight, imp_mem_designated_iff_of_mem_subalg
      (evalExt_mem_latIdx M w _) (evalExt_mem_latIdx M w _)]
    intro hbox
    rw [MLModel.evalExt_box, ← F.eightFourSubalg_latIdx w,
      sInf_downInterp_mem_designated_iff] at hbox
    rw [MLModel.evalExt_eqBox, ← F.eightFourSubalg_latIdx w,
      sInf_downInterp_mem_designated_iff]
    rintro x ⟨hwx, hlat_xw⟩
    have hmem_x : M.evalExt x φ.eqBox ∈ eightFourSubalg (F.latIdx w) :=
      hlat_xw ▸ M.evalExt_mem x _
    rw [downInterp_eq_self hmem_x, MLModel.evalExt_eqBox, hlat_xw,
      sInf_downInterp_mem_designated_iff]
    rintro y ⟨hxy, hlat_yw⟩
    have hlat_wx : F.lat w = F.lat x := (F.eightFourSubalg_latIdx w).symm.trans hlat_xw.symm
    exact hbox y (htr w x y hlat_wx (hlat_xw.trans hlat_yw.symm) hwx hxy)
  · classical
    by_contra hnot
    let p : Var := Classical.arbitrary Var
    let v : W → Var → EightFourVal := fun e _ ↦ if e = u' then .bot else .top
    have hv : ∀ e q, v e q ∈ F.lat e := fun e _ ↦ by
      simp only [v]; split_ifs
      · rw [← EightFourVal.bot_def]; exact (F.lat e).bot_mem
      · rw [← EightFourVal.top_def]; exact (F.lat e).top_mem
    let M : FourEightModel W Var := MLModel.mk F v hv
    have hw := MLModel.satisfiesExt_iff.mp (hvalid (.var p) v hv w)
    change M.evalExt w ((ExtModalFormula.var p).box.imp (ExtModalFormula.var p).eqBox.eqBox) ∈
      eightFourDesignated at hw
    rw [evalExt_imp_fourEight] at hw
    have hbox_top : M.evalExt w (ExtModalFormula.var p).box = .top := by
      rw [MLModel.evalExt_box, ← EightFourVal.top_def, ← top_le_iff]
      refine le_sInf ?_
      rintro _ ⟨z, hwz, rfl⟩
      have hzu' : z ≠ u' := fun h ↦ hnot (h ▸ hwz)
      simp [M, v, hzu', ← EightFourVal.top_def]
    have heq_u_bot : M.evalExt u (ExtModalFormula.var p).eqBox = .bot := by
      rw [MLModel.evalExt_eqBox, ← EightFourVal.bot_def, ← le_bot_iff]
      refine sInf_le ⟨u', ⟨huu', hlat₂.symm⟩, ?_⟩
      simp [M, v, ← EightFourVal.bot_def]
    have heq_w_bot : M.evalExt w (ExtModalFormula.var p).eqBox.eqBox = .bot := by
      rw [MLModel.evalExt_eqBox, ← EightFourVal.bot_def, ← le_bot_iff]
      refine sInf_le ⟨u, ⟨hwu, hlat₁.symm⟩, ?_⟩
      dsimp only
      rw [heq_u_bot, ← EightFourVal.bot_def, downInterp_bot]
    rw [hbox_top, heq_w_bot, EightFourVal.compl_top, EightFourVal.bot_sup] at hw
    simp at hw

/-- A `FourEightFrame` is transitive through difference if and only if it validates every instance
of $\Box \varphi \to \boxminus \blacksquare (\circ \varphi \land \varphi)$. -/
theorem isTransThroughDiff_iff_forall_validExtFourEight {W : Type w} {Var : Type u} [Nonempty Var]
    (F : FourEightFrame W) :
    F.IsTransThroughDiff ↔
      ∀ φ : ExtModalFormula Var,
        F.ValidExtFourEight (φ.box.imp (φ.ball.and φ).eqBox.diffBox) := by
  refine ⟨fun htr φ v hv w ↦ ?_, fun hvalid w u u' hlat₁ hlat₂ hwu huu' ↦ ?_⟩
  · let M : FourEightModel W Var := MLModel.mk F v hv
    rw [MLModel.satisfiesExt_iff]
    change M.evalExt w (φ.box.imp (φ.ball.and φ).eqBox.diffBox) ∈ eightFourDesignated
    rw [evalExt_imp_fourEight, imp_mem_designated_iff_of_mem_subalg
      (evalExt_mem_latIdx M w _) (evalExt_mem_latIdx M w _)]
    intro hbox
    rw [MLModel.evalExt_box, ← F.eightFourSubalg_latIdx w,
      sInf_downInterp_mem_designated_iff] at hbox
    have htop_diff : M.evalExt w (φ.ball.and φ).eqBox.diffBox = .top := by
      rw [MLModel.evalExt_diffBox, ← EightFourVal.top_def, ← top_le_iff]
      refine le_sInf ?_
      rintro _ ⟨x, ⟨hwx, hlat_xw⟩, rfl⟩
      have heq_top : M.evalExt x (φ.ball.and φ).eqBox = .top := by
        rw [MLModel.evalExt_eqBox, ← EightFourVal.top_def, ← top_le_iff]
        refine le_sInf ?_
        rintro _ ⟨y, ⟨hxy, hlat_yx⟩, rfl⟩
        have hwy : (w, y) ∈ F.rel := htr w x y hlat_xw.symm hlat_yx.symm hwx hxy
        have hdy := (downInterp_mem_designated_iff (F.latIdx w) (M.evalExt y φ)).mp (hbox y hwy)
        have hy_top : M.evalExt y φ = .top := by
          rcases hdy with ht | hm
          · exact ht
          · have hmem_y := evalExt_mem_latIdx M y φ
            rw [hm, mem_eightFourSubalg_iff] at hmem_y
            rcases hmem_y with hc | hc | ⟨_, hc⟩
            · cases hc
            · cases hc
            · injection hc with hidx _
              have hlat_yw : F.lat y = F.lat w :=
                (lat_eq_iff_latIdx_eq F y w).mpr hidx.symm
              exact absurd (hlat_yx.symm.trans hlat_yw) hlat_xw
        dsimp only
        rw [MLModel.evalExt_and, MLModel.evalExt_ball, hy_top, latticeBallOp_eightFour_top,
          EightFourVal.top_inf, ← EightFourVal.top_def, downInterp_top, downInterp_top]
      dsimp only
      rw [heq_top, ← EightFourVal.top_def, downInterp_top]
    rw [htop_diff]
    exact mem_eightFourDesignated_iff.mpr (Or.inl rfl)
  · classical
    by_contra hnot
    let p : Var := Classical.arbitrary Var
    let v : W → Var → EightFourVal := fun e _ ↦ if e = u' then .bot else .top
    have hv : ∀ e q, v e q ∈ F.lat e := fun e _ ↦ by
      simp only [v]; split_ifs
      · rw [← EightFourVal.bot_def]; exact (F.lat e).bot_mem
      · rw [← EightFourVal.top_def]; exact (F.lat e).top_mem
    let M : FourEightModel W Var := MLModel.mk F v hv
    have hw := MLModel.satisfiesExt_iff.mp (hvalid (.var p) v hv w)
    change M.evalExt w
      ((ExtModalFormula.var p).box.imp
        ((ExtModalFormula.var p).ball.and (.var p)).eqBox.diffBox) ∈ eightFourDesignated at hw
    rw [evalExt_imp_fourEight] at hw
    have hbox_top : M.evalExt w (ExtModalFormula.var p).box = .top := by
      rw [MLModel.evalExt_box, ← EightFourVal.top_def, ← top_le_iff]
      refine le_sInf ?_
      rintro _ ⟨z, hwz, rfl⟩
      have hzu' : z ≠ u' := fun h ↦ hnot (h ▸ hwz)
      simp [M, v, hzu', ← EightFourVal.top_def]
    have hand_bot : M.evalExt u' ((ExtModalFormula.var p).ball.and (.var p)) = .bot := by
      simp [M, v, ← EightFourVal.bot_def]
    have heq_bot : M.evalExt u ((ExtModalFormula.var p).ball.and (.var p)).eqBox = .bot := by
      rw [MLModel.evalExt_eqBox, ← EightFourVal.bot_def, ← le_bot_iff]
      refine sInf_le ⟨u', ⟨huu', hlat₂.symm⟩, ?_⟩
      dsimp only
      rw [hand_bot, ← EightFourVal.bot_def, downInterp_bot]
    have hdiff_bot :
        M.evalExt w ((ExtModalFormula.var p).ball.and (.var p)).eqBox.diffBox = .bot := by
      rw [MLModel.evalExt_diffBox, ← EightFourVal.bot_def, ← le_bot_iff]
      refine sInf_le ⟨u, ⟨hwu, hlat₁.symm⟩, ?_⟩
      dsimp only
      rw [heq_bot, ← EightFourVal.bot_def, downInterp_bot]
    rw [hbox_top, hdiff_bot, EightFourVal.compl_top, EightFourVal.bot_sup] at hw
    simp at hw

/-- On the literal eight-element Boolean algebra `LiteralB8` (`Fin 3 → Bool`), there exists a
three-world transitive frame satisfying `IsTransThroughDiff` that refutes
$\Box p_0 \to \boxminus \blacksquare (\circ p_0 \land p_0)$ with respect to
`literalB8Ultrafilter`. -/
theorem exists_literalB8_isTransThroughDiff_not_validExt :
    ∃ F : MLFrame literalB8LAT (Fin 3),
      F.IsTransThroughDiff ∧
        ¬ F.ValidExt (literalB8Ultrafilter : Set LiteralB8)
          ((ExtModalFormula.var (0 : ℕ)).box.imp
            (((ExtModalFormula.var 0).ball.and (.var 0)).eqBox.diffBox)) := by
  obtain ⟨hz₁_mem1, hz₁_not0, -, hdown_z₁, -⟩ := literalB8_downInterp_coatom_mem_ultrafilter
  let z₁ : LiteralB8 := (literalB8Atom 1)ᶜ
  let latFn : Fin 3 → CompleteSublattice LiteralB8
    | 0 => literalB8Subalg 0
    | 1 => literalB8Subalg 1
    | 2 => literalB8Subalg 1
  let F : MLFrame literalB8LAT (Fin 3) :=
    { nonempty_worlds := ⟨0⟩
      rel := {p : Fin 3 × Fin 3 | p.1 < p.2}
      lat := latFn
      lat_mem := fun w ↦ by fin_cases w <;> exact mem_literalB8LAT_iff.mpr ⟨_, rfl⟩ }
  refine ⟨F, fun w u u' _ _ hwu huu' ↦ lt_trans (α := Fin 3) hwu huu', fun hvalid ↦ ?_⟩
  let v : Fin 3 → ℕ → LiteralB8
    | 0, _ => ⊤
    | 1, _ => ⊤
    | 2, _ => z₁
  have hv : ∀ w q, v w q ∈ F.lat w := fun w _ ↦ by
    fin_cases w
    · exact (literalB8Subalg 0).top_mem
    · exact (literalB8Subalg 1).top_mem
    · exact hz₁_mem1
  let M : MLModel literalB8LAT (Fin 3) ℕ := MLModel.mk F v hv
  let φ : ExtModalFormula ℕ := .var 0
  have hw0 := MLModel.satisfiesExt_iff.mp (hvalid v hv 0)
  change M.evalExt 0 (φ.box.imp (φ.ball.and φ).eqBox.diffBox) ∈ literalB8Ultrafilter at hw0
  have hbox0 : M.evalExt 0 φ.box = literalB8Atom 0 := by
    rw [MLModel.evalExt_box]
    apply le_antisymm
    · refine sInf_le ⟨2, (by decide : (0 : Fin 3) < 2), ?_⟩
      simpa [M, F, latFn, v, φ, z₁] using hdown_z₁
    · refine le_sInf ?_
      rintro _ ⟨u, hu, rfl⟩
      change (0 : Fin 3) < u at hu
      fin_cases u
      · exact absurd hu (by decide)
      · simp [M, F, latFn, v, φ]
      · simpa [M, F, latFn, v, φ, z₁] using le_of_eq hdown_z₁.symm
  have hz₁_ntop : z₁ ≠ ⊤ := fun h ↦ by
    have := congr_fun h 1; simp [z₁] at this
  have hz₁_nbot : z₁ ≠ ⊥ := fun h ↦ by
    have := congr_fun h 0; simp [z₁] at this
  have hand2 : M.evalExt 2 (φ.ball.and φ) = ⊥ := by
    simp [M, F, latFn, v, φ, latticeBallOp_of_ne hz₁_ntop hz₁_nbot]
  have heq1 : M.evalExt 1 (φ.ball.and φ).eqBox = ⊥ := by
    rw [MLModel.evalExt_eqBox, ← le_bot_iff]
    refine sInf_le ⟨2, ⟨(by decide : (1 : Fin 3) < 2), rfl⟩, ?_⟩
    simp [M, F, latFn, hand2]
  have hlat10 : F.lat 1 ≠ F.lat 0 := fun h ↦ by
    change literalB8Subalg 1 = literalB8Subalg 0 at h
    exact hz₁_not0 (h ▸ hz₁_mem1)
  have hdiff0 : M.evalExt 0 (φ.ball.and φ).eqBox.diffBox = ⊥ := by
    rw [MLModel.evalExt_diffBox, ← le_bot_iff]
    refine sInf_le ⟨1, ⟨(by decide : (0 : Fin 3) < 1), hlat10⟩, ?_⟩
    simp [M, F, latFn, heq1]
  have hac_mem : (literalB8Atom 0)ᶜ ∈ literalB8Subalg 0 :=
    mem_literalB8Subalg_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))
  rw [ExtModalFormula.imp_def, MLModel.evalExt_or, MLModel.evalExt_neg, hbox0, hdiff0,
    sup_bot_eq] at hw0
  change downInterp (literalB8Subalg 0)
      (downInterp (literalB8Subalg 0) (literalB8Atom 0)ᶜ) ∈ literalB8Ultrafilter at hw0
  rw [downInterp_eq_self hac_mem, downInterp_eq_self hac_mem,
    mem_literalB8Ultrafilter_iff] at hw0
  simp at hw0

end Papers.arxiv_2602_20287

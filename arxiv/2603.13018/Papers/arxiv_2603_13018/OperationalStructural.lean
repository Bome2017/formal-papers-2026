module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander V. Gheorghiu, "Support is
   Search", arXiv:2603.13018 (v2), https://arxiv.org/abs/2603.13018. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13018.OperationalSemantics

import Mathlib.Logic.Equiv.Basic

/-!
# Structural Properties of Operational Proof Search

Height-indexed derivations (`OpDerivesN`, `FocusN`, `SearchDerivesN`), unrestricted atomic
instantiation (`OpDerives.instance_atom`), atom renaming (`lem:rename`), monotonicity with
respect to resolved clauses (`lem:mono-op`) and conjunction splitting, universal inversion
(`lem:inv`), and cut admissibility (`lem:cut`) for `OpDerives` and `SearchDerives`.

## Main declarations

- `Papers.«arxiv-2603.13018».OpDerives.instance_atom`: unrestricted `\textsc{Instance}` rule.
- `Papers.«arxiv-2603.13018».opDerives_map`, `Papers.«arxiv-2603.13018».searchDerives_map`,
  `Papers.«arxiv-2603.13018».opDerives_map_equiv`,
  `Papers.«arxiv-2603.13018».opDerives_map_finiteSupport`,
  `Papers.«arxiv-2603.13018».opDerives_replace_fresh_atom`: renaming (`lem:rename`).
- `Papers.«arxiv-2603.13018».searchDerives_mono_resolved`,
  `Papers.«arxiv-2603.13018».opDerives_mono_resolved`,
  `Papers.«arxiv-2603.13018».opDerives_mono`, `Papers.«arxiv-2603.13018».focus_mono`,
  `Papers.«arxiv-2603.13018».opDerives_insert_and_iff`: monotonicity (`lem:mono-op`).
- `Papers.«arxiv-2603.13018».opDerives_all_elim_any`,
  `Papers.«arxiv-2603.13018».opDerives_all_iff_forall_fresh`: universal inversion (`lem:inv`).
- `Papers.«arxiv-2603.13018».opDerives_cut`, `Papers.«arxiv-2603.13018».opDerives_cut_atom`,
  `Papers.«arxiv-2603.13018».searchDerives_cut`,
  `Papers.«arxiv-2603.13018».searchDerives_cut_atom`: cut admissibility (`lem:cut`).

## Source correspondence

- `support-is-search.tex` (`arXiv:2603.13018v2`, Section 2
  `lem:rename`, `lem:mono-op`, `lem:inv`, and Section 4 `lem:cut`).
-/

public section

universe u v

namespace Papers.arxiv_2603_13018

section HeightIndexedDerivations

mutual

  private inductive OpDerivesN {At : Type u} : Set (LPFormula At) → ℕ → LPFormula At → Prop where
    | focus {P : Set (LPFormula At)} {n : ℕ} {D : LPFormula At} {a : At} :
        D ∈ P → FocusN P n D a → OpDerivesN P (n + 1) (.atom a)
    | and {P : Set (LPFormula At)} {n₁ n₂ : ℕ} {G₁ G₂ : LPFormula At} :
        OpDerivesN P n₁ G₁ → OpDerivesN P n₂ G₂ → OpDerivesN P (max n₁ n₂ + 1) (.and G₁ G₂)
    | orLeft {P : Set (LPFormula At)} {n : ℕ} {G₁ G₂ : LPFormula At} :
        OpDerivesN P n G₁ → OpDerivesN P (n + 1) (.or G₁ G₂)
    | orRight {P : Set (LPFormula At)} {n : ℕ} {G₁ G₂ : LPFormula At} :
        OpDerivesN P n G₂ → OpDerivesN P (n + 1) (.or G₁ G₂)
    | imp {P : Set (LPFormula At)} {n : ℕ} {D G : LPFormula At} :
        OpDerivesN (insert D P) n G → OpDerivesN P (n + 1) (.imp D G)
    | all {P : Set (LPFormula At)} {n : ℕ} {body : LPFormula At} {a : At} :
        a ∉ LPFormula.atomsSet P → a ∉ body.atoms →
        OpDerivesN P n (body.openAtom a) → OpDerivesN P (n + 1) (.all body)

  private inductive FocusN {At : Type u} : Set (LPFormula At) → ℕ → LPFormula At → At → Prop where
    | atom {P : Set (LPFormula At)} {a : At} : FocusN P 0 (.atom a) a
    | andLeft {P : Set (LPFormula At)} {n : ℕ} {D₁ D₂ : LPFormula At} {a : At} :
        FocusN P n D₁ a → FocusN P (n + 1) (.and D₁ D₂) a
    | andRight {P : Set (LPFormula At)} {n : ℕ} {D₁ D₂ : LPFormula At} {a : At} :
        FocusN P n D₂ a → FocusN P (n + 1) (.and D₁ D₂) a
    | imp {P : Set (LPFormula At)} {n₁ n₂ : ℕ} {G D : LPFormula At} {a : At} :
        FocusN P n₁ D a → OpDerivesN P n₂ G → FocusN P (max n₁ n₂ + 1) (.imp G D) a
    | all {P : Set (LPFormula At)} {n : ℕ} {body : LPFormula At} {b a : At} :
        FocusN P n (body.openAtom b) a → FocusN P (n + 1) (.all body) a

end

private theorem opDerives_of_N {At : Type u} {P : Set (LPFormula At)} {n : ℕ} {G : LPFormula At}
    (h : OpDerivesN P n G) : OpDerives P G :=
  @OpDerivesN.rec At (fun P _ G _ ↦ OpDerives P G) (fun P _ D a _ ↦ Focus P D a)
    (fun hD _ ih ↦ .focus hD ih) (fun _ _ ih₁ ih₂ ↦ .and ih₁ ih₂)
    (fun _ ih ↦ .orLeft ih) (fun _ ih ↦ .orRight ih) (fun _ ih ↦ .imp ih)
    (fun haP hab _ ih ↦ .all haP hab ih) .atom (fun _ ih ↦ .andLeft ih)
    (fun _ ih ↦ .andRight ih) (fun _ _ ih₁ ih₂ ↦ .imp ih₁ ih₂) (fun _ ih ↦ .all ih)
    P n G h

private theorem opDerivesN_of_opDerives {At : Type u} {P : Set (LPFormula At)} {G : LPFormula At}
    (h : OpDerives P G) : ∃ n, OpDerivesN P n G :=
  @OpDerives.rec At (fun P G _ ↦ ∃ n, OpDerivesN P n G) (fun P D a _ ↦ ∃ n, FocusN P n D a)
    (fun hD _ ⟨n, hn⟩ ↦ ⟨n + 1, .focus hD hn⟩)
    (fun _ _ ⟨n₁, h₁⟩ ⟨n₂, h₂⟩ ↦ ⟨max n₁ n₂ + 1, .and h₁ h₂⟩)
    (fun _ ⟨n, h₁⟩ ↦ ⟨n + 1, .orLeft h₁⟩) (fun _ ⟨n, h₂⟩ ↦ ⟨n + 1, .orRight h₂⟩)
    (fun _ ⟨n, h₁⟩ ↦ ⟨n + 1, .imp h₁⟩) (fun haP hab _ ⟨n, h₁⟩ ↦ ⟨n + 1, .all haP hab h₁⟩)
    ⟨0, .atom⟩ (fun _ ⟨n, h₁⟩ ↦ ⟨n + 1, .andLeft h₁⟩) (fun _ ⟨n, h₂⟩ ↦ ⟨n + 1, .andRight h₂⟩)
    (fun _ _ ⟨n₁, h₁⟩ ⟨n₂, h₂⟩ ↦ ⟨max n₁ n₂ + 1, .imp h₁ h₂⟩)
    (fun _ ⟨n, h₁⟩ ↦ ⟨n + 1, .all h₁⟩) _ _ h

private inductive SearchDerivesN {At : Type u} :
    Set (LPFormula At) → ℕ → LPFormula At → Prop where
  | fact {P : Set (LPFormula At)} {a : At} : Elaboration P (.atom a) → SearchDerivesN P 0 (.atom a)
  | backchain {P : Set (LPFormula At)} {n : ℕ} {G : LPFormula At} {a : At} :
      Elaboration P (.imp G (.atom a)) → SearchDerivesN P n G → SearchDerivesN P (n + 1) (.atom a)
  | and {P : Set (LPFormula At)} {n₁ n₂ : ℕ} {G₁ G₂ : LPFormula At} :
      SearchDerivesN P n₁ G₁ → SearchDerivesN P n₂ G₂ →
        SearchDerivesN P (max n₁ n₂ + 1) (.and G₁ G₂)
  | orLeft {P : Set (LPFormula At)} {n : ℕ} {G₁ G₂ : LPFormula At} :
      SearchDerivesN P n G₁ → SearchDerivesN P (n + 1) (.or G₁ G₂)
  | orRight {P : Set (LPFormula At)} {n : ℕ} {G₁ G₂ : LPFormula At} :
      SearchDerivesN P n G₂ → SearchDerivesN P (n + 1) (.or G₁ G₂)
  | imp {P : Set (LPFormula At)} {n : ℕ} {D G : LPFormula At} :
      SearchDerivesN (insert D P) n G → SearchDerivesN P (n + 1) (.imp D G)
  | all {P : Set (LPFormula At)} {n : ℕ} {body : LPFormula At} {a : At} :
      a ∉ LPFormula.atomsSet P → a ∉ body.atoms →
      SearchDerivesN P n (body.openAtom a) → SearchDerivesN P (n + 1) (.all body)

private theorem searchDerives_of_N {At : Type u} {P : Set (LPFormula At)} {n : ℕ}
    {G : LPFormula At} (h : SearchDerivesN P n G) : SearchDerives P G := by
  induction h with
  | fact hE => exact .fact hE
  | backchain hE _ ih => exact .backchain hE ih
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | orLeft _ ih => exact .orLeft ih
  | orRight _ ih => exact .orRight ih
  | imp _ ih => exact .imp ih
  | all haP hab _ ih => exact .all haP hab ih

private theorem searchDerivesN_of_searchDerives {At : Type u} {P : Set (LPFormula At)}
    {G : LPFormula At} (h : SearchDerives P G) : ∃ n, SearchDerivesN P n G := by
  induction h with
  | fact hE => exact ⟨0, .fact hE⟩
  | backchain hE _ ih => exact ⟨ih.choose + 1, .backchain hE ih.choose_spec⟩
  | and _ _ ih₁ ih₂ => exact ⟨max ih₁.choose ih₂.choose + 1, .and ih₁.choose_spec ih₂.choose_spec⟩
  | orLeft _ ih => exact ⟨ih.choose + 1, .orLeft ih.choose_spec⟩
  | orRight _ ih => exact ⟨ih.choose + 1, .orRight ih.choose_spec⟩
  | imp _ ih => exact ⟨ih.choose + 1, .imp ih.choose_spec⟩
  | all haP hab _ ih => exact ⟨ih.choose + 1, .all haP hab ih.choose_spec⟩

/-- Unrestricted `\textsc{Instance}` rule: if `∀ X, body ∈ P` and `P, body[b/X] ⊢_O G`, then
`P ⊢_O G` for any atom `b : At`. -/
theorem OpDerives.instance_atom {At : Type u} {P : Set (LPFormula At)} {body G : LPFormula At}
    (b : At) (hbody : LPFormula.all body ∈ P)
    (h : OpDerives (insert (body.openAtom b) P) G) : OpDerives P G :=
  @OpDerives.rec At
    (fun Q G _ ↦ ∀ P', LPFormula.all body ∈ P' → Q = insert (body.openAtom b) P' → OpDerives P' G)
    (fun Q D a _ ↦ ∀ P', LPFormula.all body ∈ P' → Q = insert (body.openAtom b) P' → Focus P' D a)
    (fun hDQ _ ih P' hP' hEq ↦ by
      have hf' := ih P' hP' hEq
      subst hEq
      rcases Set.mem_insert_iff.mp hDQ with rfl | hDP
      · exact .focus hP' (.all hf')
      · exact .focus hDP hf')
    (fun _ _ ih₁ ih₂ P' hP' hEq ↦ .and (ih₁ P' hP' hEq) (ih₂ P' hP' hEq))
    (fun _ ih P' hP' hEq ↦ .orLeft (ih P' hP' hEq))
    (fun _ ih P' hP' hEq ↦ .orRight (ih P' hP' hEq))
    (fun _ ih P' hP' hEq ↦ .imp (ih (insert _ P') (Set.mem_insert_of_mem _ hP')
      (by rw [hEq, Set.insert_comm])))
    (fun haQ hab _ ih P' hP' hEq ↦ .all
      (fun hmem ↦ haQ (hEq ▸ LPFormula.atomsSet_mono (Set.subset_insert _ _) hmem))
      hab (ih P' hP' hEq))
    (fun _ _ _ ↦ .atom)
    (fun _ ih P' hP' hEq ↦ .andLeft (ih P' hP' hEq))
    (fun _ ih P' hP' hEq ↦ .andRight (ih P' hP' hEq))
    (fun _ _ ih₁ ih₂ P' hP' hEq ↦ .imp (ih₁ P' hP' hEq) (ih₂ P' hP' hEq))
    (fun _ ih P' hP' hEq ↦ .all (ih P' hP' hEq))
    (insert (body.openAtom b) P) G h P hbody rfl

end HeightIndexedDerivations

section Renaming

private theorem atomsSet_compl_infinite_insert {At : Type u} {P : Set (LPFormula At)}
    (hP : (LPFormula.atomsSet P)ᶜ.Infinite) (D : LPFormula At) :
    (LPFormula.atomsSet (insert D P))ᶜ.Infinite := by
  rw [LPFormula.atomsSet_insert]
  exact (hP.sdiff D.atoms_finite).mono (by
    rintro x ⟨hxP, hxD⟩ (hxD' | hxP')
    · exact hxD hxD'
    · exact hxP hxP')

private theorem map_image_congr {At : Type u} {At' : Type v} {σ σ' : At → At'}
    {P : Set (LPFormula At)} (h : ∀ x ∈ LPFormula.atomsSet P, σ' x = σ x) :
    LPFormula.map σ' '' P = LPFormula.map σ '' P := by
  ext D
  simp only [Set.mem_image]
  constructor <;> rintro ⟨E, hE, rfl⟩ <;> refine ⟨E, hE, ?_⟩
  · exact (LPFormula.map_congr fun x hx ↦ h x ⟨E, hE, hx⟩).symm
  · exact LPFormula.map_congr fun x hx ↦ h x ⟨E, hE, hx⟩

private theorem map_image_id {At : Type u} {f : At → At} {P : Set (LPFormula At)}
    (h : ∀ x ∈ LPFormula.atomsSet P, f x = x) : LPFormula.map f '' P = P :=
  (map_image_congr (σ := id) h).trans (by ext E; simp)

private theorem map_image_update_eq {At : Type u} {At' : Type v} (σ : At → At') {σ' : At → At'}
    {P : Set (LPFormula At)} {a : At} (haP : a ∉ LPFormula.atomsSet P)
    (hupd : ∀ x, x ≠ a → σ' x = σ x) : LPFormula.map σ' '' P = LPFormula.map σ '' P :=
  map_image_congr fun x hx ↦ hupd x (fun heq ↦ haP (heq ▸ hx))

private theorem map_image_update_id {At : Type u} {f : At → At} {P : Set (LPFormula At)} {a : At}
    (haP : a ∉ LPFormula.atomsSet P) (hupd : ∀ x, x ≠ a → f x = x) :
    LPFormula.map f '' P = P :=
  map_image_id fun x hx ↦ hupd x (fun heq ↦ haP (heq ▸ hx))

private theorem openAtom_map_update {At : Type u} {At' : Type v} (σ : At → At') {σ' : At → At'}
    {body : LPFormula At} {a : At} (b : At') (hab : a ∉ body.atoms)
    (hupd : ∀ x, x ≠ a → σ' x = σ x) (ha : σ' a = b) :
    (body.openAtom a).map σ' = (body.map σ).openAtom b := by
  rw [LPFormula.map_openAtom, ha, LPFormula.map_congr fun x hx ↦ hupd x (fun heq ↦ hab (heq ▸ hx))]

private theorem opDerivesN_map {At : Type u} {At' : Type v} {σ : At → At'}
    {P : Set (LPFormula At)} {n : ℕ} {G : LPFormula At}
    (hPσinf : (LPFormula.atomsSet (LPFormula.map σ '' P))ᶜ.Infinite)
    (h : OpDerivesN P n G) : OpDerivesN (LPFormula.map σ '' P) n (G.map σ) := by
  classical
  refine (@OpDerivesN.rec At
    (fun P n G _ ↦ ∀ σ : At → At', (LPFormula.atomsSet (LPFormula.map σ '' P))ᶜ.Infinite →
      OpDerivesN (LPFormula.map σ '' P) n (G.map σ))
    (fun P n D a _ ↦ ∀ σ : At → At', (LPFormula.atomsSet (LPFormula.map σ '' P))ᶜ.Infinite →
      FocusN (LPFormula.map σ '' P) n (D.map σ) (σ a))
    (fun hD _ ih σ hinf ↦ .focus (Set.mem_image_of_mem _ hD) (ih σ hinf))
    (fun _ _ ih₁ ih₂ σ hinf ↦ .and (ih₁ σ hinf) (ih₂ σ hinf))
    (fun _ ih σ hinf ↦ .orLeft (ih σ hinf))
    (fun _ ih σ hinf ↦ .orRight (ih σ hinf))
    (fun {P _ D _} _ ih σ hinf ↦ .imp <| by
      have hIns : (LPFormula.atomsSet (LPFormula.map σ '' insert D P))ᶜ.Infinite := by
        rw [Set.image_insert_eq]; exact atomsSet_compl_infinite_insert hinf (D.map σ)
      simpa [Set.image_insert_eq] using ih σ hIns)
    (fun {P _ body a} haP hab _ ih σ hinf ↦ by
      obtain ⟨b, hbP, hbb⟩ := (hinf.sdiff (body.map σ).atoms_finite).nonempty
      let σ' : At → At' := fun x ↦ if x = a then b else σ x
      have hupd : ∀ x, x ≠ a → σ' x = σ x := fun x hx ↦ by simp [σ', hx]
      have hPeq := map_image_update_eq σ haP hupd
      have h' := ih σ' (by rwa [hPeq])
      rw [hPeq, openAtom_map_update σ b hab hupd (by simp [σ'])] at h'
      exact .all hbP hbb h')
    (fun _ _ ↦ .atom)
    (fun _ ih σ hinf ↦ .andLeft (ih σ hinf))
    (fun _ ih σ hinf ↦ .andRight (ih σ hinf))
    (fun _ _ ih₁ ih₂ σ hinf ↦ .imp (ih₁ σ hinf) (ih₂ σ hinf))
    (fun _ ih σ hinf ↦ by
      have h' := ih σ hinf; rw [LPFormula.map_openAtom] at h'; exact .all h')
    P n G h) σ hPσinf

/-- Functoriality of `OpDerives` under an arbitrary atom renaming `σ : At → At'` (`lem:rename`),
assuming `Pσ` leaves infinitely many fresh atoms in `At'`. -/
theorem opDerives_map {At : Type u} {At' : Type v} (σ : At → At')
    {P : Set (LPFormula At)} {G : LPFormula At}
    (hPσinf : (LPFormula.atomsSet (LPFormula.map σ '' P))ᶜ.Infinite)
    (h : OpDerives P G) : OpDerives (LPFormula.map σ '' P) (G.map σ) := by
  rcases opDerivesN_of_opDerives h with ⟨n, hn⟩
  exact opDerives_of_N (opDerivesN_map hPσinf hn)

/-- Functoriality of `OpDerives` under an arbitrary atom renaming `σ : At → At'` (`lem:rename`)
for finite programs over `[Infinite At']`. -/
theorem opDerives_map_finite {At : Type u} {At' : Type v} [Infinite At'] (σ : At → At')
    {P : Set (LPFormula At)} (hP : P.Finite) {G : LPFormula At}
    (h : OpDerives P G) : OpDerives (LPFormula.map σ '' P) (G.map σ) :=
  opDerives_map σ (LPFormula.atomsSet_finite (hP.image _)).infinite_compl h

private theorem searchDerivesN_map {At : Type u} {At' : Type v} (σ : At → At')
    {P : Set (LPFormula At)} {n : ℕ} {G : LPFormula At}
    (hPσinf : (LPFormula.atomsSet (LPFormula.map σ '' P))ᶜ.Infinite)
    (h : SearchDerivesN P n G) : SearchDerivesN (LPFormula.map σ '' P) n (G.map σ) := by
  classical
  induction h generalizing σ with
  | fact hE => exact .fact (hE.map σ)
  | backchain hE _ ih => exact .backchain (hE.map σ) (ih σ hPσinf)
  | and _ _ ih₁ ih₂ => exact .and (ih₁ σ hPσinf) (ih₂ σ hPσinf)
  | orLeft _ ih => exact .orLeft (ih σ hPσinf)
  | orRight _ ih => exact .orRight (ih σ hPσinf)
  | @imp P _ D _ _ ih =>
    apply SearchDerivesN.imp
    have hIns : (LPFormula.atomsSet (LPFormula.map σ '' insert D P))ᶜ.Infinite := by
      rw [Set.image_insert_eq]; exact atomsSet_compl_infinite_insert hPσinf (D.map σ)
    simpa [Set.image_insert_eq] using ih σ hIns
  | @all P _ body a haP hab _ ih =>
    obtain ⟨b, hbP, hbb⟩ := (hPσinf.sdiff (body.map σ).atoms_finite).nonempty
    let σ' : At → At' := fun x ↦ if x = a then b else σ x
    have hupd : ∀ x, x ≠ a → σ' x = σ x := fun x hx ↦ by simp [σ', hx]
    have hPeq := map_image_update_eq σ haP hupd
    have h' := ih σ' (by rwa [hPeq])
    rw [hPeq, openAtom_map_update σ b hab hupd (by simp [σ'])] at h'
    exact .all hbP hbb h'

/-- Functoriality of `SearchDerives` under an arbitrary atom renaming `σ : At → At'` (`lem:rename`),
assuming `Pσ` leaves infinitely many fresh atoms in `At'`. -/
theorem searchDerives_map {At : Type u} {At' : Type v} (σ : At → At')
    {P : Set (LPFormula At)} {G : LPFormula At}
    (hPσinf : (LPFormula.atomsSet (LPFormula.map σ '' P))ᶜ.Infinite)
    (h : SearchDerives P G) : SearchDerives (LPFormula.map σ '' P) (G.map σ) := by
  rcases searchDerivesN_of_searchDerives h with ⟨n, hn⟩
  exact searchDerives_of_N (searchDerivesN_map σ hPσinf hn)

/-- Functoriality of `SearchDerives` under an arbitrary atom renaming `σ : At → At'` (`lem:rename`)
for finite programs over `[Infinite At']`. -/
theorem searchDerives_map_finite {At : Type u} {At' : Type v} [Infinite At'] (σ : At → At')
    {P : Set (LPFormula At)} (hP : P.Finite) {G : LPFormula At}
    (h : SearchDerives P G) : SearchDerives (LPFormula.map σ '' P) (G.map σ) :=
  searchDerives_map σ (LPFormula.atomsSet_finite (hP.image _)).infinite_compl h

/-- Equivariance of `OpDerives` under an equivalence `e : At ≃ At'`. -/
theorem opDerives_map_equiv {At : Type u} {At' : Type v} (e : At ≃ At')
    {P : Set (LPFormula At)} {G : LPFormula At} (h : OpDerives P G) :
    OpDerives (LPFormula.map e '' P) (G.map e) :=
  @OpDerives.rec At
    (fun P G _ ↦ OpDerives (LPFormula.map e '' P) (G.map e))
    (fun P D a _ ↦ Focus (LPFormula.map e '' P) (D.map e) (e a))
    (fun hD _ ih ↦ .focus (Set.mem_image_of_mem _ hD) ih)
    (fun _ _ ih₁ ih₂ ↦ .and ih₁ ih₂) (fun _ ih ↦ .orLeft ih) (fun _ ih ↦ .orRight ih)
    (fun _ ih ↦ .imp (by simpa [Set.image_insert_eq] using ih))
    (fun {P body a} haP hab _ ih ↦ by
      have haP' : e a ∉ LPFormula.atomsSet (LPFormula.map e '' P) := by
        rintro ⟨_, ⟨D, hD, rfl⟩, hmem⟩
        rw [LPFormula.atoms_map] at hmem
        rcases hmem with ⟨x, hx, hxa⟩
        exact haP ⟨D, hD, e.injective hxa ▸ hx⟩
      have hab' : e a ∉ (body.map e).atoms := by
        rw [LPFormula.atoms_map]
        rintro ⟨x, hx, hxa⟩
        exact hab (e.injective hxa ▸ hx)
      rw [LPFormula.map_openAtom] at ih
      exact .all haP' hab' ih)
    .atom (fun _ ih ↦ .andLeft ih) (fun _ ih ↦ .andRight ih) (fun _ _ ih₁ ih₂ ↦ .imp ih₁ ih₂)
    (fun _ ih ↦ by rw [LPFormula.map_openAtom] at ih; exact .all ih) P G h

private theorem opDerivesN_rename_openAtom {At : Type u} {P : Set (LPFormula At)} {n : ℕ}
    (hPinf : (LPFormula.atomsSet P)ᶜ.Infinite) {body : LPFormula At} {a : At} (b : At)
    (haP : a ∉ LPFormula.atomsSet P) (hab : a ∉ body.atoms)
    (h : OpDerivesN P n (body.openAtom a)) : OpDerivesN P n (body.openAtom b) := by
  classical
  let f : At → At := fun x ↦ if x = a then b else x
  have hupd : ∀ x, x ≠ a → f x = x := fun x hx ↦ by simp [f, hx]
  have hPeq : LPFormula.map f '' P = P := map_image_update_id haP hupd
  have h' := opDerivesN_map (σ := f) (by rwa [hPeq]) h
  rwa [hPeq, openAtom_map_update id b hab hupd (by simp [f]), LPFormula.map_id] at h'

/-- Functoriality of `OpDerives` under finitely supported atom renamings `f : At → At`. -/
theorem opDerives_map_finiteSupport {At : Type u} (f : At → At)
    (hfin : {x : At | f x ≠ x}.Finite) {P : Set (LPFormula At)}
    (hPinf : (LPFormula.atomsSet P)ᶜ.Infinite) {G : LPFormula At}
    (h : OpDerives P G) :
    OpDerives ((fun E : LPFormula At ↦ E.map f) '' P) (G.map f) := by
  have hPfinf : (LPFormula.atomsSet (LPFormula.map f '' P))ᶜ.Infinite := by
    refine (hPinf.sdiff (hfin.image f)).mono ?_
    rintro y ⟨hyP, hyfS⟩ ⟨_, ⟨E, hE, rfl⟩, hyφ⟩
    rw [LPFormula.atoms_map] at hyφ
    rcases hyφ with ⟨x, hx, rfl⟩
    by_cases hfx : f x = x
    · exact hyP ⟨E, hE, hfx.symm ▸ hx⟩
    · exact hyfS ⟨x, hfx, rfl⟩
  exact opDerives_map f hPfinf h

/-- Replacing an atom `c ∉ atomsSet P` in `P ⊢_O c` with any atom `b : At` preserves
derivability under `P`. -/
theorem opDerives_replace_fresh_atom {At : Type u} {P : Set (LPFormula At)}
    (hPinf : (LPFormula.atomsSet P)ᶜ.Infinite) {c : At} (hcP : c ∉ LPFormula.atomsSet P)
    (b : At) (h : OpDerives P (.atom c)) : OpDerives P (.atom b) := by
  classical
  let f : At → At := fun x ↦ if x = c then b else x
  have hmapP : LPFormula.map f '' P = P :=
    map_image_update_id hcP fun x hx ↦ by simp [f, hx]
  have h' := opDerives_map f (by rwa [hmapP]) h
  rw [hmapP] at h'
  simpa [f] using h'

end Renaming

section MonotonicityAndElaboration

private theorem elaboration_mono_resolved_map {At : Type u}
    {P₀ Δ Q₀ : Set (LPFormula At)} {τ : At → At} {D : LPFormula At}
    (hPQ : ResolvedClauses P₀ ⊆ ResolvedClauses Q₀)
    (hτ : ∀ x ∈ LPFormula.atomsSet P₀, τ x = x)
    (hD : Elaboration (P₀ ∪ Δ) D) (hRes : IsResolvedClause D) :
    Elaboration (Q₀ ∪ LPFormula.map τ '' Δ) (D.map τ) := by
  have hmem : D ∈ ResolvedClauses (P₀ ∪ Δ) := mem_resolvedClauses_iff.mpr ⟨hD, hRes⟩
  rw [resolvedClauses_union_iff] at hmem
  rcases hmem with hP₀ | hΔ
  · have hP₀map : LPFormula.map τ '' P₀ = P₀ := map_image_id hτ
    have hDmap : D.map τ ∈ ResolvedClauses P₀ := by
      rw [← hP₀map]; exact resolvedClauses_map τ hP₀
    exact (mem_resolvedClauses_iff.mp (hPQ hDmap)).1.mono Set.subset_union_left
  · exact (mem_resolvedClauses_iff.mp (resolvedClauses_map τ hΔ)).1.mono Set.subset_union_right

private theorem searchDerivesN_mono_resolved_aux {At : Type u} {n : ℕ}
    {P₀ Q₀ : Set (LPFormula At)} (hPQ : ResolvedClauses P₀ ⊆ ResolvedClauses Q₀)
    {R : Set (LPFormula At)} {G : LPFormula At} (h : SearchDerivesN R n G) :
    ∀ (Δ : Set (LPFormula At)) (τ : At → At), R = P₀ ∪ Δ →
      (∀ x ∈ LPFormula.atomsSet P₀, τ x = x) →
      (LPFormula.atomsSet (Q₀ ∪ LPFormula.map τ '' Δ))ᶜ.Infinite →
      SearchDerivesN (Q₀ ∪ LPFormula.map τ '' Δ) n (G.map τ) := by
  classical
  induction h with
  | fact hE =>
    intro Δ τ hR hτ _
    subst hR
    exact .fact (elaboration_mono_resolved_map hPQ hτ hE (by simp))
  | backchain hE _ ih =>
    intro Δ τ hR hτ hQinf
    subst hR
    exact .backchain (elaboration_mono_resolved_map hPQ hτ hE (by simp)) (ih Δ τ rfl hτ hQinf)
  | and _ _ ih₁ ih₂ => intro Δ τ hR hτ hQinf; exact .and (ih₁ Δ τ hR hτ hQinf) (ih₂ Δ τ hR hτ hQinf)
  | orLeft _ ih => intro Δ τ hR hτ hQinf; exact .orLeft (ih Δ τ hR hτ hQinf)
  | orRight _ ih => intro Δ τ hR hτ hQinf; exact .orRight (ih Δ τ hR hτ hQinf)
  | @imp _ _ D _ _ ih =>
    intro Δ τ hR hτ hQinf
    apply SearchDerivesN.imp
    have hQinf' : (LPFormula.atomsSet (Q₀ ∪ LPFormula.map τ '' insert D Δ))ᶜ.Infinite := by
      rw [Set.image_insert_eq, Set.union_insert]
      exact atomsSet_compl_infinite_insert hQinf (D.map τ)
    simpa [Set.image_insert_eq, Set.union_insert] using
      ih (insert D Δ) τ (by rw [hR, Set.union_insert]) hτ hQinf'
  | @all _ _ body a haR hab _ ih =>
    intro Δ τ hR hτ hQinf
    obtain ⟨b, hbQ, hbb⟩ := (hQinf.sdiff (body.map τ).atoms_finite).nonempty
    let τ' : At → At := fun x ↦ if x = a then b else τ x
    have hupd : ∀ x, x ≠ a → τ' x = τ x := fun x hx ↦ by simp [τ', hx]
    have haPΔ : a ∉ LPFormula.atomsSet (P₀ ∪ Δ) := hR ▸ haR
    have hτ' : ∀ x ∈ LPFormula.atomsSet P₀, τ' x = x := fun x hx ↦ by
      have hxa : x ≠ a := fun heq ↦ haPΔ (LPFormula.atomsSet_mono Set.subset_union_left (heq ▸ hx))
      rw [hupd x hxa, hτ x hx]
    have hΔeq := map_image_update_eq τ
      (fun h ↦ haPΔ (LPFormula.atomsSet_mono Set.subset_union_right h)) hupd
    have h' := ih Δ τ' hR hτ' (by rwa [hΔeq])
    rw [hΔeq, openAtom_map_update τ b hab hupd (by simp [τ'])] at h'
    exact .all hbQ hbb h'

private theorem searchDerivesN_mono_resolved {At : Type u} {n : ℕ}
    {P Q : Set (LPFormula At)} {G : LPFormula At}
    (hPQ : ResolvedClauses P ⊆ ResolvedClauses Q)
    (hQinf : (LPFormula.atomsSet Q)ᶜ.Infinite)
    (h : SearchDerivesN P n G) : SearchDerivesN Q n G := by
  simpa using searchDerivesN_mono_resolved_aux hPQ h ∅ id (by simp) (fun _ _ ↦ rfl)
    (by simpa using hQinf)

/-- Monotonicity of `SearchDerives` with respect to resolved clauses (`lem:mono-op`) when `Q`
leaves infinitely many fresh atoms. -/
theorem searchDerives_mono_resolved {At : Type u} {P Q : Set (LPFormula At)} {G : LPFormula At}
    (hPQ : ResolvedClauses P ⊆ ResolvedClauses Q)
    (hQinf : (LPFormula.atomsSet Q)ᶜ.Infinite) (h : SearchDerives P G) :
    SearchDerives Q G := by
  rcases searchDerivesN_of_searchDerives h with ⟨n, hn⟩
  exact searchDerives_of_N (searchDerivesN_mono_resolved hPQ hQinf hn)

/-- Monotonicity of `OpDerives` with respect to resolved clauses (`lem:mono-op`) when `Q`
leaves infinitely many fresh atoms. -/
theorem opDerives_mono_resolved {At : Type u} {P Q : Set (LPFormula At)} {G : LPFormula At}
    (hPQ : ResolvedClauses P ⊆ ResolvedClauses Q)
    (hQinf : (LPFormula.atomsSet Q)ᶜ.Infinite) (h : OpDerives P G) :
    OpDerives Q G :=
  searchDerives_to_opDerives
    (searchDerives_mono_resolved hPQ hQinf (opDerives_to_searchDerives h))

/-- Monotonicity of `SearchDerives` (`lem:mono-op`) when `Q` leaves infinitely many fresh atoms.
-/
theorem searchDerives_mono {At : Type u} {P Q : Set (LPFormula At)} {G : LPFormula At}
    (hPQ : P ⊆ Q) (hQinf : (LPFormula.atomsSet Q)ᶜ.Infinite) (h : SearchDerives P G) :
    SearchDerives Q G :=
  searchDerives_mono_resolved (resolvedClauses_mono hPQ) hQinf h

/-- Monotonicity of `SearchDerives` (`lem:mono-op`) for finite programs over `[Infinite At]`. -/
theorem searchDerives_mono_finite {At : Type u} [Infinite At] {P Q : Set (LPFormula At)}
    {G : LPFormula At} (hPQ : P ⊆ Q) (hQ : Q.Finite) (h : SearchDerives P G) :
    SearchDerives Q G :=
  searchDerives_mono hPQ (LPFormula.atomsSet_finite hQ).infinite_compl h

/-- Monotonicity of `OpDerives` (`lem:mono-op`) when `Q` leaves infinitely many fresh atoms. -/
theorem opDerives_mono {At : Type u} {P Q : Set (LPFormula At)} {G : LPFormula At}
    (hPQ : P ⊆ Q) (hQinf : (LPFormula.atomsSet Q)ᶜ.Infinite) (h : OpDerives P G) :
    OpDerives Q G :=
  opDerives_mono_resolved (resolvedClauses_mono hPQ) hQinf h

/-- Monotonicity of `OpDerives` (`lem:mono-op`) for finite programs over `[Infinite At]`. -/
theorem opDerives_mono_finite {At : Type u} [Infinite At] {P Q : Set (LPFormula At)}
    {G : LPFormula At} (hPQ : P ⊆ Q) (hQ : Q.Finite) (h : OpDerives P G) :
    OpDerives Q G :=
  opDerives_mono hPQ (LPFormula.atomsSet_finite hQ).infinite_compl h

private theorem focus_mono_by_size {At : Type u} (k : ℕ) :
    ∀ D : LPFormula At, D.size ≤ k →
      ∀ (P Q : Set (LPFormula At)) (a : At),
        ResolvedClauses P ⊆ ResolvedClauses Q →
        (LPFormula.atomsSet Q)ᶜ.Infinite → Focus P D a → Focus Q D a := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro D hDsize P Q a hPQ hQinf hf
    cases hf with
    | atom => exact .atom
    | @andLeft _ D₁ _ _ hf₁ =>
      exact .andLeft (ih D₁.size (by simp only [LPFormula.size_and] at hDsize; omega)
        D₁ le_rfl P Q a hPQ hQinf hf₁)
    | @andRight _ _ D₂ _ hf₂ =>
      exact .andRight (ih D₂.size (by simp only [LPFormula.size_and] at hDsize; omega)
        D₂ le_rfl P Q a hPQ hQinf hf₂)
    | @imp _ _ D₁ _ hfD hG =>
      exact .imp (ih D₁.size (by simp only [LPFormula.size_imp] at hDsize; omega)
        D₁ le_rfl P Q a hPQ hQinf hfD) (opDerives_mono_resolved hPQ hQinf hG)
    | @all _ body b _ hfBody =>
      have hlt : (body.openAtom b).size < k := by
        simp only [LPFormula.size_all, LPFormula.size_openAtom] at hDsize ⊢; omega
      exact .all (ih _ hlt (body.openAtom b) le_rfl P Q a hPQ hQinf hfBody)

/-- Monotonicity of `Focus` when `Q` leaves infinitely many fresh atoms. -/
theorem focus_mono {At : Type u} {P Q : Set (LPFormula At)} {D : LPFormula At} {a : At}
    (hPQ : P ⊆ Q) (hQinf : (LPFormula.atomsSet Q)ᶜ.Infinite) (h : Focus P D a) :
    Focus Q D a :=
  focus_mono_by_size D.size D le_rfl P Q a (resolvedClauses_mono hPQ) hQinf h

/-- Monotonicity of `Focus` for finite programs over `[Infinite At]`. -/
theorem focus_mono_finite {At : Type u} [Infinite At] {P Q : Set (LPFormula At)}
    {D : LPFormula At} {a : At} (hPQ : P ⊆ Q) (hQ : Q.Finite) (h : Focus P D a) :
    Focus Q D a :=
  focus_mono hPQ (LPFormula.atomsSet_finite hQ).infinite_compl h

private theorem searchDerives_of_resolvedClauses_of_atomsSet_eq {At : Type u}
    {P Q : Set (LPFormula At)} {G : LPFormula At}
    (hres : ResolvedClauses P ⊆ ResolvedClauses Q)
    (hatoms : LPFormula.atomsSet P = LPFormula.atomsSet Q)
    (h : SearchDerives P G) : SearchDerives Q G := by
  induction h generalizing Q with
  | fact hE =>
    exact .fact (mem_resolvedClauses_iff.mp (hres (mem_resolvedClauses_iff.mpr ⟨hE, by simp⟩))).1
  | backchain hE _ ih =>
    exact .backchain
      (mem_resolvedClauses_iff.mp (hres (mem_resolvedClauses_iff.mpr ⟨hE, by simp⟩))).1
      (ih hres hatoms)
  | and _ _ ih₁ ih₂ => exact .and (ih₁ hres hatoms) (ih₂ hres hatoms)
  | orLeft _ ih => exact .orLeft (ih hres hatoms)
  | orRight _ ih => exact .orRight (ih hres hatoms)
  | @imp _ D _ _ ih =>
    exact .imp (ih (by
      rw [resolvedClauses_insert, resolvedClauses_insert]
      exact Set.union_subset_union_right _ hres)
      (by rw [LPFormula.atomsSet_insert, LPFormula.atomsSet_insert, hatoms]))
  | all haP hab _ ih => exact .all (hatoms ▸ haP) hab (ih hres hatoms)

/-- Splitting a conjunctive clause preserves `SearchDerives` (`support-is-search.tex`, Section 2).
-/
theorem searchDerives_insert_and_iff {At : Type u} (D₁ D₂ : LPFormula At)
    (P : Set (LPFormula At)) (G : LPFormula At) :
    SearchDerives (insert (.and D₁ D₂) P) G ↔ SearchDerives (insert D₁ (insert D₂ P)) G := by
  have hatoms : LPFormula.atomsSet (insert (.and D₁ D₂) P) =
      LPFormula.atomsSet (insert D₁ (insert D₂ P)) := by
    simp [LPFormula.atomsSet_insert, LPFormula.atoms_and, Set.union_assoc]
  have hres := resolvedClauses_insert_and D₁ D₂ P
  exact ⟨searchDerives_of_resolvedClauses_of_atomsSet_eq hres.subset hatoms,
    searchDerives_of_resolvedClauses_of_atomsSet_eq hres.symm.subset hatoms.symm⟩

/-- Splitting a conjunctive clause preserves `OpDerives` (`support-is-search.tex`, Section 2). -/
theorem opDerives_insert_and_iff {At : Type u} (D₁ D₂ : LPFormula At)
    (P : Set (LPFormula At)) (G : LPFormula At) :
    OpDerives (insert (.and D₁ D₂) P) G ↔ OpDerives (insert D₁ (insert D₂ P)) G := by
  simp only [← searchDerives_iff_opDerives]
  exact searchDerives_insert_and_iff D₁ D₂ P G

end MonotonicityAndElaboration

section Inversion

/-- Universal inversion (`lem:inv` (iii)): any derived `P ⊢_O ∀ X, body` yields every atomic
instance `P ⊢_O body[b/X]`. -/
theorem opDerives_all_elim_any {At : Type u} {P : Set (LPFormula At)}
    (hPinf : (LPFormula.atomsSet P)ᶜ.Infinite) {body : LPFormula At}
    (h : OpDerives P (.all body)) (b : At) : OpDerives P (body.openAtom b) := by
  classical
  cases h with
  | @all _ _ c hcP hcb h₁ =>
    let f : At → At := fun x ↦ if x = c then b else x
    have hupd : ∀ x, x ≠ c → f x = x := fun x hx ↦ by simp [f, hx]
    have hmapP : LPFormula.map f '' P = P := map_image_update_id hcP hupd
    have h' := opDerives_map f (by rwa [hmapP]) h₁
    rwa [hmapP, openAtom_map_update id b hcb hupd (by simp [f]), LPFormula.map_id] at h'

/-- Universal inversion (`lem:inv` (iii)) for `SearchDerives`. -/
theorem searchDerives_all_elim_any {At : Type u} {P : Set (LPFormula At)}
    (hPinf : (LPFormula.atomsSet P)ᶜ.Infinite) {body : LPFormula At}
    (h : SearchDerives P (.all body)) (b : At) : SearchDerives P (body.openAtom b) :=
  opDerives_to_searchDerives (opDerives_all_elim_any hPinf (searchDerives_to_opDerives h) b)

/-- Characterization of `OpDerives P (.all body)` by universal quantification over fresh atoms. -/
theorem opDerives_all_iff_forall_fresh {At : Type u} {P : Set (LPFormula At)}
    (hPinf : (LPFormula.atomsSet P)ᶜ.Infinite) (body : LPFormula At) :
    OpDerives P (.all body) ↔
      ∀ a : At, a ∉ LPFormula.atomsSet P → a ∉ body.atoms → OpDerives P (body.openAtom a) := by
  constructor
  · intro h b _ _
    exact opDerives_all_elim_any hPinf h b
  · intro h
    obtain ⟨a, haP, hab⟩ := (hPinf.sdiff body.atoms_finite).nonempty
    exact .all haP hab (h a haP hab)

/-- Characterization of `SearchDerives P (.all body)` by universal quantification over fresh atoms.
-/
theorem searchDerives_all_iff_forall_fresh {At : Type u} {P : Set (LPFormula At)}
    (hPinf : (LPFormula.atomsSet P)ᶜ.Infinite) (body : LPFormula At) :
    SearchDerives P (.all body) ↔
      ∀ a : At, a ∉ LPFormula.atomsSet P → a ∉ body.atoms → SearchDerives P (body.openAtom a) := by
  simp only [searchDerives_iff_opDerives]
  exact opDerives_all_iff_forall_fresh hPinf body

end Inversion

section CutAdmissibility

private theorem opDerives_cut_by_size {At : Type u} (k : ℕ) :
    (∀ D : LPFormula At, D.size ≤ k →
      ∀ P Q G, (LPFormula.atomsSet (P ∪ Q))ᶜ.Infinite →
        OpDerives P D → OpDerives (insert D Q) G → OpDerives (P ∪ Q) G) ∧
    (∀ D : LPFormula At, D.size ≤ k →
      ∀ P Q a, (LPFormula.atomsSet (P ∪ Q))ᶜ.Infinite →
        OpDerives P D → Focus (P ∪ Q) D a → OpDerives (P ∪ Q) (.atom a)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hPrincipal : ∀ D : LPFormula At, D.size ≤ k →
        ∀ P Q a, (LPFormula.atomsSet (P ∪ Q))ᶜ.Infinite →
          OpDerives P D → Focus (P ∪ Q) D a → OpDerives (P ∪ Q) (.atom a) := by
      intro D hDsize
      cases D with
      | atom c =>
        intro P Q a hPQinf hPD hf
        rw [hf.atom_eq] at hPD
        exact opDerives_mono Set.subset_union_left hPQinf hPD
      | bvar _ => intro _ _ _ _ _ hf; exact absurd hf (Focus.not_bvar _ _ _)
      | and D₁ D₂ =>
        intro P Q a hPQinf hPD hf
        have ⟨h₁, h₂⟩ := OpDerives.and_iff.mp hPD
        cases hf with
        | andLeft hf₁ =>
          exact (ih D₁.size (by simp only [LPFormula.size_and] at hDsize; omega)).2
            D₁ le_rfl P Q a hPQinf h₁ hf₁
        | andRight hf₂ =>
          exact (ih D₂.size (by simp only [LPFormula.size_and] at hDsize; omega)).2
            D₂ le_rfl P Q a hPQinf h₂ hf₂
      | or _ _ => intro _ _ _ _ _ hf; exact absurd hf (Focus.not_or _ _ _ _)
      | imp G₁ D₂ =>
        intro P Q a hPQinf hPD hf
        have hG₁lt : G₁.size < k := by simp only [LPFormula.size_imp] at hDsize; omega
        have hD₂lt : D₂.size < k := by simp only [LPFormula.size_imp] at hDsize; omega
        have ⟨hf₂, hPQG₁⟩ := hf.imp_elim
        have hCutG₁ : OpDerives ((P ∪ Q) ∪ P) D₂ :=
          (ih G₁.size hG₁lt).1 G₁ le_rfl (P ∪ Q) P D₂
            (by simpa [Set.union_assoc, Set.union_comm, Set.union_left_comm] using hPQinf)
            hPQG₁ (OpDerives.imp_iff.mp hPD)
        have hPQD₂ : OpDerives (P ∪ Q) D₂ := by
          simpa [Set.union_assoc, Set.union_comm, Set.union_left_comm] using hCutG₁
        simpa [Set.union_assoc] using (ih D₂.size hD₂lt).2 D₂ le_rfl (P ∪ Q) Q a
          (by simpa [Set.union_assoc] using hPQinf) hPQD₂ (by simpa [Set.union_assoc] using hf₂)
      | all body =>
        intro P Q a hPQinf hPD hf
        cases hf with
        | @all _ _ b _ hf' =>
          have hPinf : (LPFormula.atomsSet P)ᶜ.Infinite := hPQinf.mono
            (Set.compl_subset_compl.mpr (LPFormula.atomsSet_mono Set.subset_union_left))
          have hblt : (body.openAtom b).size < k := by
            simp only [LPFormula.size_all, LPFormula.size_openAtom] at hDsize ⊢; omega
          exact (ih (body.openAtom b).size hblt).2 (body.openAtom b) le_rfl P Q a hPQinf
            (opDerives_all_elim_any hPinf hPD b) hf'
    refine ⟨?_, hPrincipal⟩
    intro D hDsize P Q G hPQinf hPD hDQG
    have hCutN : ∀ n,
        (∀ Q G, (LPFormula.atomsSet (P ∪ Q))ᶜ.Infinite →
          OpDerivesN (insert D Q) n G → OpDerives (P ∪ Q) G) ∧
        (∀ Q D' a, (LPFormula.atomsSet (P ∪ Q))ᶜ.Infinite →
          FocusN (insert D Q) n D' a → Focus (P ∪ Q) D' a) := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ihn =>
        constructor
        · intro Q' G' hPQ'inf hder
          cases hder with
          | @focus _ m D' a hmem hf =>
            have hf' := (ihn m (Nat.lt_succ_self m)).2 Q' D' a hPQ'inf hf
            rcases Set.mem_insert_iff.mp hmem with hEq | hQ'
            · rw [hEq] at hf'; exact hPrincipal D hDsize P Q' a hPQ'inf hPD hf'
            · exact .focus (Set.mem_union_right P hQ') hf'
          | @and _ m₁ m₂ G₁ G₂ h₁ h₂ =>
            exact .and ((ihn m₁ (Nat.lt_succ_of_le (le_max_left _ _))).1 Q' G₁ hPQ'inf h₁)
              ((ihn m₂ (Nat.lt_succ_of_le (le_max_right _ _))).1 Q' G₂ hPQ'inf h₂)
          | @orLeft _ m G₁ _ h₁ => exact .orLeft ((ihn m (Nat.lt_succ_self m)).1 Q' G₁ hPQ'inf h₁)
          | @orRight _ m _ G₂ h₂ => exact .orRight ((ihn m (Nat.lt_succ_self m)).1 Q' G₂ hPQ'inf h₂)
          | @imp _ m D₀ G₀ h₁ =>
            apply OpDerives.imp
            rw [Set.insert_comm] at h₁
            have hPQ₀inf : (LPFormula.atomsSet (P ∪ insert D₀ Q'))ᶜ.Infinite := by
              rw [Set.union_insert]; exact atomsSet_compl_infinite_insert hPQ'inf D₀
            simpa [Set.union_insert] using
              (ihn m (Nat.lt_succ_self m)).1 (insert D₀ Q') G₀ hPQ₀inf h₁
          | @all _ m body _ hcDQ' hcb h₁ =>
            obtain ⟨b, hbPQ', hbb⟩ := (hPQ'inf.sdiff body.atoms_finite).nonempty
            have hDQ'inf : (LPFormula.atomsSet (insert D Q'))ᶜ.Infinite :=
              atomsSet_compl_infinite_insert (hPQ'inf.mono
                (Set.compl_subset_compl.mpr (LPFormula.atomsSet_mono Set.subset_union_right))) D
            have hren := opDerivesN_rename_openAtom hDQ'inf b hcDQ' hcb h₁
            exact .all hbPQ' hbb ((ihn m (Nat.lt_succ_self m)).1 Q' (body.openAtom b) hPQ'inf hren)
        · intro Q' D' a hPQ'inf hf
          cases hf with
          | atom => exact .atom
          | @andLeft _ m D₁ _ _ h₁ =>
            exact .andLeft ((ihn m (Nat.lt_succ_self m)).2 Q' D₁ a hPQ'inf h₁)
          | @andRight _ m _ D₂ _ h₂ =>
            exact .andRight ((ihn m (Nat.lt_succ_self m)).2 Q' D₂ a hPQ'inf h₂)
          | @imp _ m₁ m₂ G₁ D₁ _ hf' hg =>
            exact .imp ((ihn m₁ (Nat.lt_succ_of_le (le_max_left _ _))).2 Q' D₁ a hPQ'inf hf')
              ((ihn m₂ (Nat.lt_succ_of_le (le_max_right _ _))).1 Q' G₁ hPQ'inf hg)
          | @all _ m body b _ h₁ =>
            exact .all ((ihn m (Nat.lt_succ_self m)).2 Q' (body.openAtom b) a hPQ'inf h₁)
    rcases opDerivesN_of_opDerives hDQG with ⟨n, hn⟩
    exact (hCutN n).1 Q G hPQinf hn

/-- Cut admissibility (`lem:cut`): if `P ⊢_O D` and `Q, D ⊢_O G`, then `P ∪ Q ⊢_O G`
(assuming `P ∪ Q` leaves infinitely many fresh atoms). -/
theorem opDerives_cut {At : Type u} {P Q : Set (LPFormula At)} {D G : LPFormula At}
    (hPQinf : (LPFormula.atomsSet (P ∪ Q))ᶜ.Infinite)
    (hPD : OpDerives P D) (hDQG : OpDerives (insert D Q) G) :
    OpDerives (P ∪ Q) G :=
  (opDerives_cut_by_size D.size).1 D le_rfl P Q G hPQinf hPD hDQG

/-- Cut admissibility (`lem:cut`) for finite programs over `[Infinite At]`. -/
theorem opDerives_cut_finite {At : Type u} [Infinite At] {P Q : Set (LPFormula At)}
    {D G : LPFormula At} (hP : P.Finite) (hQ : Q.Finite)
    (hPD : OpDerives P D) (hDQG : OpDerives (insert D Q) G) :
    OpDerives (P ∪ Q) G :=
  opDerives_cut (LPFormula.atomsSet_finite (hP.union hQ)).infinite_compl hPD hDQG

/-- Same-program cut admissibility: if `P ⊢_O D` and `P, D ⊢_O G`, then `P ⊢_O G`. -/
theorem opDerives_cut_self {At : Type u} {P : Set (LPFormula At)} {D G : LPFormula At}
    (hPinf : (LPFormula.atomsSet P)ᶜ.Infinite)
    (hPD : OpDerives P D) (hDPG : OpDerives (insert D P) G) :
    OpDerives P G := by
  simpa using opDerives_cut (by simpa using hPinf) hPD hDPG

/-- Atomic cut admissibility (`support-is-search.tex`, Section 2): if `P ⊢_O A` and
`P, A ⊢_O G`, then `P ⊢_O G`. -/
theorem opDerives_cut_atom {At : Type u} {P : Set (LPFormula At)}
    (hPinf : (LPFormula.atomsSet P)ᶜ.Infinite) {a : At} {G : LPFormula At}
    (hPa : OpDerives P (.atom a)) (hPaG : OpDerives (insert (.atom a) P) G) :
    OpDerives P G :=
  opDerives_cut_self hPinf hPa hPaG

/-- Cut admissibility (`lem:cut`) for `SearchDerives`: if `P ⊢_O D` and `Q, D ⊢_O G`, then
`P ∪ Q ⊢_O G`. -/
theorem searchDerives_cut {At : Type u} {P Q : Set (LPFormula At)} {D G : LPFormula At}
    (hPQinf : (LPFormula.atomsSet (P ∪ Q))ᶜ.Infinite)
    (hPD : SearchDerives P D) (hDQG : SearchDerives (insert D Q) G) :
    SearchDerives (P ∪ Q) G :=
  opDerives_to_searchDerives
    (opDerives_cut hPQinf (searchDerives_to_opDerives hPD) (searchDerives_to_opDerives hDQG))

/-- Cut admissibility (`lem:cut`) for `SearchDerives` on finite programs over `[Infinite At]`. -/
theorem searchDerives_cut_finite {At : Type u} [Infinite At] {P Q : Set (LPFormula At)}
    {D G : LPFormula At} (hP : P.Finite) (hQ : Q.Finite)
    (hPD : SearchDerives P D) (hDQG : SearchDerives (insert D Q) G) :
    SearchDerives (P ∪ Q) G :=
  searchDerives_cut (LPFormula.atomsSet_finite (hP.union hQ)).infinite_compl hPD hDQG

/-- Same-program cut admissibility for `SearchDerives`: if `P ⊢_O D` and `P, D ⊢_O G`, then
`P ⊢_O G`. -/
theorem searchDerives_cut_self {At : Type u} {P : Set (LPFormula At)} {D G : LPFormula At}
    (hPinf : (LPFormula.atomsSet P)ᶜ.Infinite)
    (hPD : SearchDerives P D) (hDPG : SearchDerives (insert D P) G) :
    SearchDerives P G := by
  simpa using searchDerives_cut (by simpa using hPinf) hPD hDPG

/-- Atomic cut admissibility for `SearchDerives` (`support-is-search.tex`, Section 2): if
`P ⊢_O A` and `P, A ⊢_O G`, then `P ⊢_O G`. -/
theorem searchDerives_cut_atom {At : Type u} {P : Set (LPFormula At)}
    (hPinf : (LPFormula.atomsSet P)ᶜ.Infinite) {a : At} {G : LPFormula At}
    (hPa : SearchDerives P (.atom a)) (hPaG : SearchDerives (insert (.atom a) P) G) :
    SearchDerives P G :=
  searchDerives_cut_self hPinf hPa hPaG

end CutAdmissibility

end Papers.arxiv_2603_13018

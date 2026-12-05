module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zalán Gyenis, "Two questions of
   Kowalski-Słomczyńska", arXiv:2607.19414, https://arxiv.org/abs/2607.19414. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Pseudocomplemented.LeePoset
public import Papers.arxiv_2607_19414.CounterexamplePoset

/-!
# Variety Membership $\mathbf{A} \in \mathsf{Pa}_3$ (Gyenis, Lemma 1)

Proof of Lemma 1 (`\label{lemma:1}`) of Zalán Gyenis, "Two questions of
Kowalski–Słomczyńska" (`arXiv:2607.19414`): the eight-element dual distributive $p$-algebra
`GyenisAlgebra` belongs to the third Lee variety `FirstOrder.Language.leeVariety 3`
($\mathbf{A} \in \mathsf{Pa}_3$).

Following the paper's proof directly:
1. Construct the surjective $\mathrm{pp}$-morphism `gyenisCoverMap` from the disjoint union of
   four copies of `LeePoset 3` onto `GyenisPoset`, sending the copy indexed by $t \in \min(P)$
   onto $\{t\} \cup \mathrm{M}(t)$ (`gyenisCoverMap_surjective`).
2. Dualize along `PPMorphism.dualHom`, `UpperSet.sigmaEquiv`, and
   `LeeAlgebra.dualLeePosetEquiv 3` to obtain a `pAlgLanguage`-embedding
   `gyenisAlgebraEmbedding` from `GyenisAlgebra` into `(Fin 4 → LeeAlgebra 3)`.
3. Deduce `(FirstOrder.Language.leeVariety 3).Models GyenisAlgebra`
   (`gyenisAlgebra_models_leeVariety3`) from `leeAlgebra_models_leeVariety 3`, product closure,
   and embedding pullback, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2607.19414».gyenisCoverFun`
- `Papers.«arxiv-2607.19414».gyenisCoverMap`
- `Papers.«arxiv-2607.19414».gyenisCoverMap_surjective`
- `Papers.«arxiv-2607.19414».gyenisCoverDualHom`
- `Papers.«arxiv-2607.19414».gyenisCoverDualHom_injective`
- `Papers.«arxiv-2607.19414».gyenisAlgebraEmbedding`
- `Papers.«arxiv-2607.19414».gyenisAlgebra_models_leeVariety3`

## Source correspondence

- `to-share.tex`, `\label{lemma:1}` (`arXiv:2607.19414`):
  `gyenisCoverMap`, `gyenisCoverMap_surjective`, `gyenisCoverDualHom`,
  `gyenisAlgebraEmbedding`, and `gyenisAlgebra_models_leeVariety3`.
-/

public section

namespace Papers.arxiv_2607_19414

open FirstOrder.Language
open ComplPseudocomplementedLattice (PAlgHom LeeAlgebra LeePoset PPMorphism)
open scoped ComplPseudocomplementedLattice

/-- Underlying map from the disjoint union `Σ _ : Fin 4, LeePoset 3` of four copies of
`LeePoset 3` onto `GyenisPoset`, mapping copy `0` to `{t_abc, a, b, c}`, copy `1` to
`{t_abd, a, b, d}`, copy `2` to `{t_acd, a, c, d}`, and copy `3` to `{t_bcd, b, c, d}`. -/
def gyenisCoverFun : (Σ _ : Fin 4, LeePoset 3) → GyenisPoset
  | ⟨⟨0, _⟩, .bot⟩ => .t_abc
  | ⟨⟨0, _⟩, .atom ⟨0, _⟩⟩ => .a
  | ⟨⟨0, _⟩, .atom ⟨1, _⟩⟩ => .b
  | ⟨⟨0, _⟩, .atom ⟨2, _⟩⟩ => .c
  | ⟨⟨1, _⟩, .bot⟩ => .t_abd
  | ⟨⟨1, _⟩, .atom ⟨0, _⟩⟩ => .a
  | ⟨⟨1, _⟩, .atom ⟨1, _⟩⟩ => .b
  | ⟨⟨1, _⟩, .atom ⟨2, _⟩⟩ => .d
  | ⟨⟨2, _⟩, .bot⟩ => .t_acd
  | ⟨⟨2, _⟩, .atom ⟨0, _⟩⟩ => .a
  | ⟨⟨2, _⟩, .atom ⟨1, _⟩⟩ => .c
  | ⟨⟨2, _⟩, .atom ⟨2, _⟩⟩ => .d
  | ⟨⟨3, _⟩, .bot⟩ => .t_bcd
  | ⟨⟨3, _⟩, .atom ⟨0, _⟩⟩ => .b
  | ⟨⟨3, _⟩, .atom ⟨1, _⟩⟩ => .c
  | ⟨⟨3, _⟩, .atom ⟨2, _⟩⟩ => .d

@[simp]
theorem gyenisCoverFun_zero_bot : gyenisCoverFun ⟨0, .bot⟩ = .t_abc := by rfl
@[simp]
theorem gyenisCoverFun_zero_atom_zero : gyenisCoverFun ⟨0, .atom 0⟩ = .a := by rfl
@[simp]
theorem gyenisCoverFun_zero_atom_one : gyenisCoverFun ⟨0, .atom 1⟩ = .b := by rfl
@[simp]
theorem gyenisCoverFun_zero_atom_two : gyenisCoverFun ⟨0, .atom 2⟩ = .c := by rfl
@[simp]
theorem gyenisCoverFun_one_bot : gyenisCoverFun ⟨1, .bot⟩ = .t_abd := by rfl
@[simp]
theorem gyenisCoverFun_one_atom_zero : gyenisCoverFun ⟨1, .atom 0⟩ = .a := by rfl
@[simp]
theorem gyenisCoverFun_one_atom_one : gyenisCoverFun ⟨1, .atom 1⟩ = .b := by rfl
@[simp]
theorem gyenisCoverFun_one_atom_two : gyenisCoverFun ⟨1, .atom 2⟩ = .d := by rfl
@[simp]
theorem gyenisCoverFun_two_bot : gyenisCoverFun ⟨2, .bot⟩ = .t_acd := by rfl
@[simp]
theorem gyenisCoverFun_two_atom_zero : gyenisCoverFun ⟨2, .atom 0⟩ = .a := by rfl
@[simp]
theorem gyenisCoverFun_two_atom_one : gyenisCoverFun ⟨2, .atom 1⟩ = .c := by rfl
@[simp]
theorem gyenisCoverFun_two_atom_two : gyenisCoverFun ⟨2, .atom 2⟩ = .d := by rfl
@[simp]
theorem gyenisCoverFun_three_bot : gyenisCoverFun ⟨3, .bot⟩ = .t_bcd := by rfl
@[simp]
theorem gyenisCoverFun_three_atom_zero : gyenisCoverFun ⟨3, .atom 0⟩ = .b := by rfl
@[simp]
theorem gyenisCoverFun_three_atom_one : gyenisCoverFun ⟨3, .atom 1⟩ = .c := by rfl
@[simp]
theorem gyenisCoverFun_three_atom_two : gyenisCoverFun ⟨3, .atom 2⟩ = .d := by rfl

private lemma gyenisCoverFun_monotone : Monotone gyenisCoverFun := by
  rintro ⟨i, x⟩ ⟨j, y⟩ hle
  obtain ⟨h1, hxy⟩ := Sigma.le_def.mp hle
  cases h1
  fin_cases i <;> cases x with
  | bot =>
    cases y with
    | bot => decide
    | atom v => fin_cases v <;> decide
  | atom u =>
    fin_cases u <;> cases y with
    | bot => exact False.elim hxy
    | atom v =>
      fin_cases v <;> first | exact False.elim (by revert hxy; decide) | decide

private lemma gyenisCoverFun_map_maxAbove (p : Σ _ : Fin 4, LeePoset 3) :
    gyenisCoverFun '' Order.maxAbove p = Order.maxAbove (gyenisCoverFun p) := by
  rcases p with ⟨i, x⟩
  rw [Order.maxAbove_sigma, Set.image_image]
  cases x with
  | atom u =>
    rw [LeePoset.maxAbove_atom, Set.image_singleton]
    fin_cases i <;> fin_cases u <;> simp
  | bot =>
    rw [LeePoset.maxAbove_bot (by decide : 1 ≤ 3), ← Set.range_comp]
    fin_cases i
    · dsimp only [gyenisCoverFun]
      rw [GyenisPoset.maxAbove_t_abc]
      ext z
      simp only [Set.mem_range, Function.comp_apply, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨u, rfl⟩; fin_cases u <;> simp
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    · dsimp only [gyenisCoverFun]
      rw [GyenisPoset.maxAbove_t_abd]
      ext z
      simp only [Set.mem_range, Function.comp_apply, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨u, rfl⟩; fin_cases u <;> simp
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    · dsimp only [gyenisCoverFun]
      rw [GyenisPoset.maxAbove_t_acd]
      ext z
      simp only [Set.mem_range, Function.comp_apply, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨u, rfl⟩; fin_cases u <;> simp
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    · dsimp only [gyenisCoverFun]
      rw [GyenisPoset.maxAbove_t_bcd]
      ext z
      simp only [Set.mem_range, Function.comp_apply, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨u, rfl⟩; fin_cases u <;> simp
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩

/-- Explicit $\mathrm{pp}$-morphism `(Σ _ : Fin 4, LeePoset 3) →ₚₚ GyenisPoset` covering
`GyenisPoset` by four copies of `LeePoset 3`. -/
def gyenisCoverMap : (Σ _ : Fin 4, LeePoset 3) →ₚₚ GyenisPoset where
  toFun := gyenisCoverFun
  monotone' := gyenisCoverFun_monotone
  map_maxAbove' := gyenisCoverFun_map_maxAbove

/-- Definitional expansion of `gyenisCoverMap`. -/
theorem gyenisCoverMap_def :
    (gyenisCoverMap : (Σ _ : Fin 4, LeePoset 3) → GyenisPoset) = gyenisCoverFun := by
  rfl

/-- Application of `gyenisCoverMap`. -/
@[simp, grind =]
theorem gyenisCoverMap_apply (p : Σ _ : Fin 4, LeePoset 3) :
    gyenisCoverMap p = gyenisCoverFun p := by
  rfl

/-- `gyenisCoverMap` is surjective onto `GyenisPoset`. -/
theorem gyenisCoverMap_surjective : Function.Surjective gyenisCoverMap := by
  intro y
  cases y with
  | a => exact ⟨⟨0, .atom 0⟩, rfl⟩
  | b => exact ⟨⟨0, .atom 1⟩, rfl⟩
  | c => exact ⟨⟨0, .atom 2⟩, rfl⟩
  | d => exact ⟨⟨1, .atom 2⟩, rfl⟩
  | t_abc => exact ⟨⟨0, .bot⟩, rfl⟩
  | t_abd => exact ⟨⟨1, .bot⟩, rfl⟩
  | t_acd => exact ⟨⟨2, .bot⟩, rfl⟩
  | t_bcd => exact ⟨⟨3, .bot⟩, rfl⟩

/-- Contravariant $p$-algebra homomorphism `GyenisAlgebra →ₚ (Fin 4 → (UpperSet (LeePoset 3))ᵒᵈ)`
dual to `gyenisCoverMap` composed with `UpperSet.sigmaEquiv`. -/
def gyenisCoverDualHom : PAlgHom GyenisAlgebra (Fin 4 → (UpperSet (LeePoset 3))ᵒᵈ) :=
  (UpperSet.sigmaEquiv (fun _ : Fin 4 ↦ LeePoset 3)).toPAlgHom.comp
    (PPMorphism.dualHom gyenisCoverMap)

/-- Definitional expansion of `gyenisCoverDualHom`. -/
theorem gyenisCoverDualHom_def :
    gyenisCoverDualHom =
      (UpperSet.sigmaEquiv (fun _ : Fin 4 ↦ LeePoset 3)).toPAlgHom.comp
        (PPMorphism.dualHom gyenisCoverMap) := by
  rfl

/-- Application of `gyenisCoverDualHom`. -/
@[simp, grind =]
theorem gyenisCoverDualHom_apply (U : GyenisAlgebra) :
    gyenisCoverDualHom U =
      UpperSet.sigmaEquiv (fun _ : Fin 4 ↦ LeePoset 3)
        (PPMorphism.dualHom gyenisCoverMap U) := by
  rfl

/-- `gyenisCoverDualHom` is injective since `gyenisCoverMap` is surjective. -/
theorem gyenisCoverDualHom_injective : Function.Injective gyenisCoverDualHom :=
  (UpperSet.sigmaEquiv (fun _ : Fin 4 ↦ LeePoset 3)).injective.comp
    (PPMorphism.dualHom_injective_of_surjective gyenisCoverMap_surjective)

/-- Explicit `pAlgLanguage`-embedding of `GyenisAlgebra` into the four-fold product
`Fin 4 → LeeAlgebra 3`, dual to `gyenisCoverMap` via `LeeAlgebra.dualLeePosetEquiv 3`. -/
noncomputable def gyenisAlgebraEmbedding :
    Embedding pAlgLanguage GyenisAlgebra (Fin 4 → LeeAlgebra 3) :=
  let embDual : Embedding pAlgLanguage GyenisAlgebra (Fin 4 → (UpperSet (LeePoset 3))ᵒᵈ) :=
    { toFun := gyenisCoverDualHom
      inj' := gyenisCoverDualHom_injective
      map_fun' := @fun _ op x ↦ funext fun i ↦ by
        cases op
        · exact congr_fun (map_sup gyenisCoverDualHom (x 0) (x 1)) i
        · exact congr_fun (map_inf gyenisCoverDualHom (x 0) (x 1)) i
        · exact congr_fun (gyenisCoverDualHom.map_compl (x 0)) i
        · exact congr_fun gyenisCoverDualHom.map_bot i
        · exact congr_fun gyenisCoverDualHom.map_top i
      map_rel' := @fun _ r ↦ Empty.elim r }
  let isoPi :
      FirstOrder.Language.Equiv pAlgLanguage (Fin 4 → (UpperSet (LeePoset 3))ᵒᵈ)
        (Fin 4 → LeeAlgebra 3) :=
    FirstOrder.Language.Equiv.piCongrRight fun _ ↦
      (LeeAlgebra.dualLeePosetEquiv 3).symm.toLanguageEquiv
  isoPi.toEmbedding.comp embDual

/-- Coordinate evaluation of `gyenisAlgebraEmbedding`. -/
@[simp, grind =]
theorem gyenisAlgebraEmbedding_apply (U : GyenisAlgebra) (i : Fin 4) :
    gyenisAlgebraEmbedding U i =
      (LeeAlgebra.dualLeePosetEquiv 3).symm (gyenisCoverDualHom U i) := by
  rfl

/-- **Gyenis `arXiv:2607.19414`, Lemma 1** (`\label{lemma:1}`): `GyenisAlgebra` models the
third Lee variety `leeVariety 3` ($\mathbf{A} \in \mathsf{Pa}_3$). -/
theorem gyenisAlgebra_models_leeVariety3 :
    (leeVariety 3).Models GyenisAlgebra :=
  Variety.Models.of_injective gyenisAlgebraEmbedding.toHom gyenisAlgebraEmbedding.injective
    (Variety.Models.pi fun _ : Fin 4 ↦ leeAlgebra_models_leeVariety 3)

end Papers.arxiv_2607_19414

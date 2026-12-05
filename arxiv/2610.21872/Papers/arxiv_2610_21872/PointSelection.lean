module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Bec, Thomas Le Corre, Aurélien
   Garivier, "On Minimum Divergence for Distribution Reconstruction", arXiv:2610.21872,
   https://arxiv.org/abs/2610.21872. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Free Moment Families, Constant Translations, and Point Selection

Linear-algebraic foundations for moment families $\mathcal{T} = (T^0, T^1, \dots, T^k)$ on
$\mathbb{R}$ with $T^0 \equiv 1$ in Justin Bec, Thomas Le Corre, and Aurélien Garivier,
*On Minimum Divergence for Distribution Reconstruction* (`arXiv:2610.21872`).

## Main declarations

- Moment families and translations: `IsFreeMomentFamily`,
  `nonconstMoments`, `translateMomentFamily`,
  `momentSpan`, `finiteMomentSpan`,
  `momentSpan_translateMomentFamily`,
  `finiteMomentSpan_translateMomentFamily`,
  `IsFreeMomentFamily.translate`, `exists_ne_nonconstMoments`.
- Point selection: `finSupportMomentSubspace`,
  `finSupportUnion`, `restrictComplFinSupportUnion`,
  `restrictedMomentSpan`, `restrictedMomentDim`,
  `finite_finSupportUnion`, `infinite_compl_finSupportUnion`,
  `one_le_restrictedMomentDim`, `injOn_restrict_compl_union`,
  `exists_injective_eval_bijective`,
  `exists_eval_equiv_compl_union`, `evalFiniteMomentSpanEquiv`,
  `restrictedMomentDim_eq_one_iff`,
  `two_le_restrictedMomentDim_of_atMostTwo`,
  `restrictedMomentDim_and_exists_ne_of_atMostTwo`.
- Concrete families: `isFreeMomentFamily_monomials`,
  `isFreeMomentFamily_affine`.

## Source correspondence

- `preprint.tex`:
  - Section 2 (lines 175–188) and Section 3.1 / Figures 2–3: `IsFreeMomentFamily`,
    `nonconstMoments`, `momentSpan`, `isFreeMomentFamily_affine`, `isFreeMomentFamily_monomials`.
  - `\label{rem:finite}` (lines 698–712): `finiteMomentSpan`, `mem_finiteMomentSpan_iff`,
    `const_mem_finiteMomentSpan`, `restrict_mem_finiteMomentSpan`,
    `finiteDimensional_finiteMomentSpan`.
  - `\label{rem:translation}` (lines 714–721): `translateMomentFamily`,
    `momentSpan_translateMomentFamily`, `finiteMomentSpan_translateMomentFamily`,
    `IsFreeMomentFamily.translate`, `isFreeMomentFamily_translateMomentFamily_iff`.
  - `\label{lem:points}` (lines 973–1000) and Section 4 (lines 1010–1083):
    `exists_ne_nonconstMoments`, `finSupportMomentSubspace`, `finSupportUnion`,
    `restrictedMomentSpan`, `restrictedMomentDim`, `finite_finSupportUnion`,
    `one_le_restrictedMomentDim`, `injOn_restrict_compl_union`, `exists_eval_equiv_compl_union`,
    `evalFiniteMomentSpanEquiv`, `restrictedMomentDim_eq_one_iff`,
    `two_le_restrictedMomentDim_of_atMostTwo`, `restrictedMomentDim_and_exists_ne_of_atMostTwo`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_21872

variable {k : ℕ}

/-! ### 1. Free moment families, spans, and constant translations -/

/-- A family $T = (T^0, T^1, \dots, T^k)$ of functions $\mathbb{R} \to \mathbb{R}$ is free if
$T^0 \equiv 1$ and $T^0, \dots, T^k$ are $\mathbb{R}$-linearly independent. -/
def IsFreeMomentFamily (T : Fin (k + 1) → ℝ → ℝ) : Prop :=
  (∀ x, T 0 x = 1) ∧ LinearIndependent ℝ T
theorem isFreeMomentFamily_def (T : Fin (k + 1) → ℝ → ℝ) :
    IsFreeMomentFamily T = ((∀ x, T 0 x = 1) ∧ LinearIndependent ℝ T) := rfl
@[simp, grind =] theorem isFreeMomentFamily_iff {T : Fin (k + 1) → ℝ → ℝ} :
    IsFreeMomentFamily T ↔ (∀ x, T 0 x = 1) ∧ LinearIndependent ℝ T := Iff.rfl

/-- Evaluating the zeroth function of a free moment family at any point yields `1`. -/
theorem IsFreeMomentFamily.apply_zero {T : Fin (k + 1) → ℝ → ℝ} (hT : IsFreeMomentFamily T)
    (x : ℝ) : T 0 x = 1 := hT.1 x
/-- The zeroth function of a free moment family is the constant function `1`. -/
theorem IsFreeMomentFamily.zero_eq_one {T : Fin (k + 1) → ℝ → ℝ} (hT : IsFreeMomentFamily T) :
    T 0 = 1 := funext hT.1
/-- The functions in a free moment family are linearly independent over `ℝ`. -/
theorem IsFreeMomentFamily.linearIndependent {T : Fin (k + 1) → ℝ → ℝ}
    (hT : IsFreeMomentFamily T) : LinearIndependent ℝ T := hT.2

/-- Every non-initial coordinate `T j.succ` of a free moment family is non-constant on `ℝ`. -/
theorem IsFreeMomentFamily.exists_moment_succ_ne {T : Fin (k + 1) → ℝ → ℝ}
    (hT : IsFreeMomentFamily T) (j : Fin k) (c : ℝ) : ∃ x : ℝ, T j.succ x ≠ c := by
  by_contra! hconst
  have hrel : (-c : ℝ) • T 0 + T j.succ = 0 := by ext x; simp [hT.apply_zero x, hconst x]
  have hlin := linearIndependent_iff'.mp hT.linearIndependent ({0, j.succ} : Finset (Fin (k + 1)))
    (fun i ↦ if i = 0 then -c else 1)
  rw [Finset.sum_pair (Fin.succ_ne_zero j).symm] at hlin
  simp only [↓reduceIte, Fin.succ_ne_zero, one_smul] at hlin
  exact one_ne_zero (α := ℝ) (by simpa [Fin.succ_ne_zero j] using hlin hrel j.succ (by simp))

/-- The vector `(T^1(x), …, T^k(x)) ∈ ℝ^k` of non-constant moment functions evaluated at `x`. -/
def nonconstMoments (T : Fin (k + 1) → ℝ → ℝ) (x : ℝ) : Fin k → ℝ := fun j ↦ T j.succ x
theorem nonconstMoments_def (T : Fin (k + 1) → ℝ → ℝ) (x : ℝ) :
    nonconstMoments T x = fun j ↦ T j.succ x := rfl
@[simp, grind =] theorem nonconstMoments_apply (T : Fin (k + 1) → ℝ → ℝ) (x : ℝ) (j : Fin k) :
    nonconstMoments T x j = T j.succ x := rfl

/-- When `1 ≤ k` and `T` is free, for every `V : Fin k → ℝ` there exist `x` and `j` with
`T j.succ x ≠ V j`. -/
theorem exists_ne_nonconstMoments (hk : 1 ≤ k) {T : Fin (k + 1) → ℝ → ℝ}
    (hT : IsFreeMomentFamily T) (V : Fin k → ℝ) : ∃ x : ℝ, ∃ j : Fin k, T j.succ x ≠ V j :=
  let ⟨x, hx⟩ := hT.exists_moment_succ_ne ⟨0, hk⟩ (V ⟨0, hk⟩); ⟨x, ⟨0, hk⟩, hx⟩

/-- Translation `(T^0, T^1 - c_1, …, T^k - c_k)` of the non-initial moment functions by `c`. -/
def translateMomentFamily (T : Fin (k + 1) → ℝ → ℝ) (c : Fin k → ℝ) : Fin (k + 1) → ℝ → ℝ :=
  Fin.cons (T 0) (fun j x ↦ T j.succ x - c j)
theorem translateMomentFamily_def (T : Fin (k + 1) → ℝ → ℝ) (c : Fin k → ℝ) :
    translateMomentFamily T c = Fin.cons (T 0) (fun j x ↦ T j.succ x - c j) := rfl
@[simp, grind =] theorem translateMomentFamily_zero (T : Fin (k + 1) → ℝ → ℝ) (c : Fin k → ℝ) :
    translateMomentFamily T c 0 = T 0 := rfl
@[simp, grind =] theorem translateMomentFamily_succ (T : Fin (k + 1) → ℝ → ℝ) (c : Fin k → ℝ)
    (j : Fin k) (x : ℝ) : translateMomentFamily T c j.succ x = T j.succ x - c j := rfl
@[simp, grind =] theorem translateMomentFamily_zero_vec (T : Fin (k + 1) → ℝ → ℝ) :
    translateMomentFamily T 0 = T := by ext i x; refine Fin.cases rfl (fun _ ↦ ?_) i; simp
@[simp, grind =] theorem translateMomentFamily_translateMomentFamily (T : Fin (k + 1) → ℝ → ℝ)
    (c₁ c₂ : Fin k → ℝ) :
    translateMomentFamily (translateMomentFamily T c₁) c₂ = translateMomentFamily T (c₁ + c₂) := by
  ext i x; refine Fin.cases rfl (fun _ ↦ ?_) i; simp [sub_sub]
@[simp, grind =] theorem nonconstMoments_translateMomentFamily (T : Fin (k + 1) → ℝ → ℝ)
    (c : Fin k → ℝ) (x : ℝ) :
    nonconstMoments (translateMomentFamily T c) x = nonconstMoments T x - c := by ext j; simp

/-- The linear span `F = span(T^0, T^1, …, T^k)` in `ℝ → ℝ`. -/
def momentSpan (T : Fin (k + 1) → ℝ → ℝ) : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ (Set.range T)
theorem momentSpan_def (T : Fin (k + 1) → ℝ → ℝ) : momentSpan T = Submodule.span ℝ (Set.range T) :=
  rfl

/-- Membership in `momentSpan T` is equivalent to `g = fun x ↦ ∑ j, θ j * T j x`. -/
theorem mem_momentSpan_iff {T : Fin (k + 1) → ℝ → ℝ} {g : ℝ → ℝ} :
    g ∈ momentSpan T ↔ ∃ θ : Fin (k + 1) → ℝ, g = fun x ↦ ∑ j, θ j * T j x := by
  rw [momentSpan_def, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨θ, h⟩ ↦ ⟨θ, by subst h; ext x; simp⟩, fun ⟨θ, h⟩ ↦ ⟨θ, by subst h; ext x; simp⟩⟩

/-- Every coordinate function `T j` belongs to `momentSpan T`. -/
theorem moment_mem_momentSpan (T : Fin (k + 1) → ℝ → ℝ) (j : Fin (k + 1)) : T j ∈ momentSpan T :=
  Submodule.subset_span ⟨j, rfl⟩

/-- When `T 0 ≡ 1`, every constant function belongs to `momentSpan T`. -/
theorem const_mem_momentSpan {T : Fin (k + 1) → ℝ → ℝ} (hT0 : ∀ x, T 0 x = 1) (c : ℝ) :
    (fun _ : ℝ ↦ c) ∈ momentSpan T := by
  have heq : (fun _ : ℝ ↦ c) = c • T 0 := by ext x; simp [hT0 x]
  exact heq ▸ (momentSpan T).smul_mem c (moment_mem_momentSpan T 0)

/-- `momentSpan T` is finite-dimensional over `ℝ`. -/
instance finiteDimensional_momentSpan (T : Fin (k + 1) → ℝ → ℝ) :
    FiniteDimensional ℝ (momentSpan T) := FiniteDimensional.span_of_finite ℝ (Set.finite_range T)

/-- When `T` is linearly independent over `ℝ`, `momentSpan T` has dimension `k + 1`. -/
theorem finrank_momentSpan_eq {T : Fin (k + 1) → ℝ → ℝ} (hT : LinearIndependent ℝ T) :
    Module.finrank ℝ (momentSpan T) = k + 1 := by
  rw [momentSpan_def, finrank_span_eq_card hT, Fintype.card_fin]

/-- The subspace `S_X = span(T^0|_X, …, T^k|_X)` of restrictions of `momentSpan T` to `X`. -/
def finiteMomentSpan (T : Fin (k + 1) → ℝ → ℝ) (X : Finset ℝ) : Submodule ℝ (↥(X : Set ℝ) → ℝ) :=
  (momentSpan T).map (LinearMap.funLeft ℝ ℝ (Subtype.val : ↥(X : Set ℝ) → ℝ))
theorem finiteMomentSpan_def (T : Fin (k + 1) → ℝ → ℝ) (X : Finset ℝ) :
    finiteMomentSpan T X =
      (momentSpan T).map (LinearMap.funLeft ℝ ℝ (Subtype.val : ↥(X : Set ℝ) → ℝ)) := rfl

theorem mem_finiteMomentSpan_iff_exists_mem_momentSpan {T : Fin (k + 1) → ℝ → ℝ} {X : Finset ℝ}
    {g : ↥(X : Set ℝ) → ℝ} :
    g ∈ finiteMomentSpan T X ↔ ∃ f ∈ momentSpan T, (fun x : ↥(X : Set ℝ) ↦ f x) = g :=
  Submodule.mem_map

/-- Membership in `finiteMomentSpan T X` is equivalent to `g = fun x ↦ ∑ j, θ j * T j x` on `X`. -/
theorem mem_finiteMomentSpan_iff {T : Fin (k + 1) → ℝ → ℝ} {X : Finset ℝ} {g : ↥(X : Set ℝ) → ℝ} :
    g ∈ finiteMomentSpan T X ↔
      ∃ θ : Fin (k + 1) → ℝ, g = fun x : ↥(X : Set ℝ) ↦ ∑ j, θ j * T j x := by
  rw [mem_finiteMomentSpan_iff_exists_mem_momentSpan]
  refine ⟨fun ⟨f, hf, hfg⟩ ↦ ?_, fun ⟨θ, hθ⟩ ↦ ?_⟩
  · obtain ⟨θ, rfl⟩ := mem_momentSpan_iff.mp hf; exact ⟨θ, hfg.symm⟩
  · exact ⟨fun y ↦ ∑ j, θ j * T j y, mem_momentSpan_iff.mpr ⟨θ, rfl⟩, hθ.symm⟩

/-- Restricting any `g ∈ momentSpan T` to `X` produces an element of `finiteMomentSpan T X`. -/
theorem restrict_mem_finiteMomentSpan {T : Fin (k + 1) → ℝ → ℝ} {g : ℝ → ℝ} (hg : g ∈ momentSpan T)
    (X : Finset ℝ) : (fun x : ↥(X : Set ℝ) ↦ g x) ∈ finiteMomentSpan T X :=
  Submodule.mem_map_of_mem hg
/-- When `T 0 ≡ 1`, every constant function on `X` belongs to `finiteMomentSpan T X`. -/
theorem const_mem_finiteMomentSpan {T : Fin (k + 1) → ℝ → ℝ} (hT0 : ∀ x, T 0 x = 1) (X : Finset ℝ)
    (c : ℝ) : (fun _ : ↥(X : Set ℝ) ↦ c) ∈ finiteMomentSpan T X :=
  restrict_mem_finiteMomentSpan (const_mem_momentSpan hT0 c) X
/-- `finiteMomentSpan T X` is finite-dimensional over `ℝ`. -/
instance finiteDimensional_finiteMomentSpan (T : Fin (k + 1) → ℝ → ℝ) (X : Finset ℝ) :
    FiniteDimensional ℝ (finiteMomentSpan T X) := inferInstance

private lemma momentSpan_translateMomentFamily_le {T : Fin (k + 1) → ℝ → ℝ}
    (hT0 : ∀ x, T 0 x = 1) (c : Fin k → ℝ) :
    momentSpan (translateMomentFamily T c) ≤ momentSpan T := by
  rw [momentSpan_def, Submodule.span_le]; rintro _ ⟨i, rfl⟩
  refine Fin.cases (moment_mem_momentSpan T 0) (fun j ↦ ?_) i
  have heq : translateMomentFamily T c j.succ = T j.succ - fun _ ↦ c j := by ext x; simp
  exact heq ▸ (momentSpan T).sub_mem (moment_mem_momentSpan T j.succ)
    (const_mem_momentSpan hT0 (c j))

/-- Translating each `T^j` by a constant `c_j` preserves `momentSpan T` when `T^0 ≡ 1`. -/
theorem momentSpan_translateMomentFamily {T : Fin (k + 1) → ℝ → ℝ} (hT0 : ∀ x, T 0 x = 1)
    (c : Fin k → ℝ) : momentSpan (translateMomentFamily T c) = momentSpan T :=
  le_antisymm (momentSpan_translateMomentFamily_le hT0 c)
    (by simpa using momentSpan_translateMomentFamily_le (T := translateMomentFamily T c) hT0 (-c))

/-- Translating each `T^j` by a constant `c_j` preserves `finiteMomentSpan T X` when `T^0 ≡ 1`. -/
theorem finiteMomentSpan_translateMomentFamily {T : Fin (k + 1) → ℝ → ℝ} (hT0 : ∀ x, T 0 x = 1)
    (c : Fin k → ℝ) (X : Finset ℝ) :
    finiteMomentSpan (translateMomentFamily T c) X = finiteMomentSpan T X := by
  rw [finiteMomentSpan_def, finiteMomentSpan_def, momentSpan_translateMomentFamily hT0 c]

/-- Translating a free moment family by any constant vector `c` yields a free moment family. -/
theorem IsFreeMomentFamily.translate {T : Fin (k + 1) → ℝ → ℝ} (hT : IsFreeMomentFamily T)
    (c : Fin k → ℝ) : IsFreeMomentFamily (translateMomentFamily T c) := by
  refine ⟨hT.apply_zero, Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_⟩
  let g' : Fin (k + 1) → ℝ := Fin.cons (g 0 - ∑ j : Fin k, g j.succ * c j) (fun j ↦ g j.succ)
  have hsum : ∑ i : Fin (k + 1), g' i • T i = 0 := by
    ext x; have hx := congr_fun hg x; rw [Fin.sum_univ_succ] at hx ⊢
    simp only [g', Fin.cons_zero, Fin.cons_succ, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
      Pi.zero_apply, smul_eq_mul, translateMomentFamily_zero, translateMomentFamily_succ,
      hT.apply_zero x, mul_one, mul_sub, Finset.sum_sub_distrib] at hx ⊢
    linarith
  have hg' := Fintype.linearIndependent_iff.mp hT.linearIndependent g' hsum
  have hsucc : ∀ j : Fin k, g j.succ = 0 := fun j ↦ hg' j.succ
  exact fun i ↦ Fin.cases (by simpa [g', hsucc] using hg' 0) hsucc i

/-- A translated family `translateMomentFamily T c` is free if and only if `T` is free. -/
theorem isFreeMomentFamily_translateMomentFamily_iff (T : Fin (k + 1) → ℝ → ℝ) (c : Fin k → ℝ) :
    IsFreeMomentFamily (translateMomentFamily T c) ↔ IsFreeMomentFamily T :=
  ⟨fun h ↦ by simpa using h.translate (-c), fun h ↦ h.translate c⟩

/-! ### 2. Finitely supported moment functions and point selection -/

/-- The subspace `F_0 = {g ∈ F : supp(g) is finite}` of finitely supported elements of `F`. -/
def finSupportMomentSubspace (T : Fin (k + 1) → ℝ → ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {g : ℝ → ℝ | g ∈ momentSpan T ∧ (Function.support g).Finite}
  add_mem' {f g} hf hg :=
    ⟨(momentSpan T).add_mem hf.1 hg.1, (hf.2.union hg.2).subset (Function.support_add f g)⟩
  zero_mem' := ⟨(momentSpan T).zero_mem, by simp⟩
  smul_mem' c {g} hg :=
    ⟨(momentSpan T).smul_mem c hg.1,
      hg.2.subset fun x hx ↦ mt (fun h0 : g x = 0 ↦ by simp [h0]) hx⟩
theorem finSupportMomentSubspace_def (T : Fin (k + 1) → ℝ → ℝ) :
    (finSupportMomentSubspace T : Set (ℝ → ℝ)) =
      {g : ℝ → ℝ | g ∈ momentSpan T ∧ (Function.support g).Finite} := rfl
@[simp, grind =] theorem mem_finSupportMomentSubspace_iff {T : Fin (k + 1) → ℝ → ℝ} {g : ℝ → ℝ} :
    g ∈ finSupportMomentSubspace T ↔ g ∈ momentSpan T ∧ (Function.support g).Finite := Iff.rfl

/-- `finSupportMomentSubspace T` is finite-dimensional over `ℝ`. -/
instance finiteDimensional_finSupportMomentSubspace (T : Fin (k + 1) → ℝ → ℝ) :
    FiniteDimensional ℝ (finSupportMomentSubspace T) :=
  have hle : finSupportMomentSubspace T ≤ momentSpan T := fun _ hg ↦ hg.1
  Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- The union `B = ⋃_{g ∈ F_0} supp(g)` of supports of finitely supported elements of `F`. -/
def finSupportUnion (T : Fin (k + 1) → ℝ → ℝ) : Set ℝ :=
  ⋃ g ∈ finSupportMomentSubspace T, Function.support g
theorem finSupportUnion_def (T : Fin (k + 1) → ℝ → ℝ) :
    finSupportUnion T = ⋃ g ∈ finSupportMomentSubspace T, Function.support g := rfl
@[simp, grind =] theorem mem_finSupportUnion_iff {T : Fin (k + 1) → ℝ → ℝ} {x : ℝ} :
    x ∈ finSupportUnion T ↔ ∃ g ∈ finSupportMomentSubspace T, g x ≠ 0 := by
  simp [finSupportUnion_def]

/-- The support of every `g ∈ finSupportMomentSubspace T` is contained in `finSupportUnion T`. -/
theorem subset_finSupportUnion_of_mem {T : Fin (k + 1) → ℝ → ℝ} {g : ℝ → ℝ}
    (hg : g ∈ finSupportMomentSubspace T) : Function.support g ⊆ finSupportUnion T :=
  Set.subset_biUnion_of_mem hg
/-- Every `g ∈ finSupportMomentSubspace T` vanishes outside `finSupportUnion T`. -/
theorem apply_eq_zero_of_notMem_finSupportUnion {T : Fin (k + 1) → ℝ → ℝ} {g : ℝ → ℝ}
    (hg : g ∈ finSupportMomentSubspace T) {x : ℝ} (hx : x ∉ finSupportUnion T) : g x = 0 :=
  by_contra fun hgx ↦ hx (subset_finSupportUnion_of_mem hg hgx)

/-- The union `finSupportUnion T` of supports of finitely supported elements in `F` is finite. -/
theorem finite_finSupportUnion (T : Fin (k + 1) → ℝ → ℝ) : (finSupportUnion T).Finite := by
  obtain ⟨S, hS⟩ :=
    (Submodule.fg_iff_finiteDimensional (finSupportMomentSubspace T)).mpr inferInstance
  have hU : (⋃ f ∈ S, Function.support f).Finite := S.finite_toSet.biUnion fun f hf ↦ by
    have hf' : f ∈ finSupportMomentSubspace T := hS ▸ Submodule.subset_span hf; exact hf'.2
  refine hU.subset (Set.iUnion₂_subset fun g hg ↦ ?_)
  rw [← hS] at hg
  refine Submodule.span_induction (fun f hf ↦ Set.subset_biUnion_of_mem hf) (by simp)
    (fun f₁ f₂ _ _ h₁ h₂ ↦ (Function.support_add f₁ f₂).trans (Set.union_subset h₁ h₂)) ?_ hg
  exact fun c f _ hf x hx ↦ hf (mt (fun h0 : f x = 0 ↦ by simp [h0]) hx)

/-- The complement `(finSupportUnion T)ᶜ = ℝ \ B` is infinite. -/
theorem infinite_compl_finSupportUnion (T : Fin (k + 1) → ℝ → ℝ) :
    (finSupportUnion T)ᶜ.Infinite := by
  rw [Set.compl_eq_univ_sdiff]
  exact Set.Infinite.sdiff Set.infinite_univ (finite_finSupportUnion T)

/-- Linear restriction map `(ℝ → ℝ) →ₗ[ℝ] (↥(finSupportUnion T)ᶜ → ℝ)`. -/
def restrictComplFinSupportUnion (T : Fin (k + 1) → ℝ → ℝ) :
    (ℝ → ℝ) →ₗ[ℝ] (↥(finSupportUnion T)ᶜ → ℝ) := LinearMap.funLeft ℝ ℝ Subtype.val
theorem restrictComplFinSupportUnion_def (T : Fin (k + 1) → ℝ → ℝ) :
    restrictComplFinSupportUnion T = LinearMap.funLeft ℝ ℝ Subtype.val := rfl
@[simp, grind =] theorem restrictComplFinSupportUnion_apply (T : Fin (k + 1) → ℝ → ℝ) (g : ℝ → ℝ)
    (x : ↥(finSupportUnion T)ᶜ) : restrictComplFinSupportUnion T g x = g x.1 := rfl

/-- The space `F'` of restrictions of `momentSpan T` to `(finSupportUnion T)ᶜ`. -/
def restrictedMomentSpan (T : Fin (k + 1) → ℝ → ℝ) : Submodule ℝ (↥(finSupportUnion T)ᶜ → ℝ) :=
  (momentSpan T).map (restrictComplFinSupportUnion T)
theorem restrictedMomentSpan_def (T : Fin (k + 1) → ℝ → ℝ) :
    restrictedMomentSpan T = (momentSpan T).map (restrictComplFinSupportUnion T) := rfl

theorem mem_restrictedMomentSpan_iff {T : Fin (k + 1) → ℝ → ℝ} {f : ↥(finSupportUnion T)ᶜ → ℝ} :
    f ∈ restrictedMomentSpan T ↔ ∃ g ∈ momentSpan T, restrictComplFinSupportUnion T g = f :=
  Submodule.mem_map
/-- Restricting any `g ∈ momentSpan T` to `(finSupportUnion T)ᶜ` yields an element of `F'`. -/
theorem restrictComplFinSupportUnion_mem_restrictedMomentSpan {T : Fin (k + 1) → ℝ → ℝ}
    {g : ℝ → ℝ} (hg : g ∈ momentSpan T) :
    restrictComplFinSupportUnion T g ∈ restrictedMomentSpan T := Submodule.mem_map_of_mem hg
/-- When `T 0 ≡ 1`, every constant function on `(finSupportUnion T)ᶜ` belongs to `F'`. -/
theorem const_mem_restrictedMomentSpan {T : Fin (k + 1) → ℝ → ℝ} (hT0 : ∀ x, T 0 x = 1) (c : ℝ) :
    (fun _ : ↥(finSupportUnion T)ᶜ ↦ c) ∈ restrictedMomentSpan T :=
  restrictComplFinSupportUnion_mem_restrictedMomentSpan (const_mem_momentSpan hT0 c)
/-- `restrictedMomentSpan T` is finite-dimensional over `ℝ`. -/
instance finiteDimensional_restrictedMomentSpan (T : Fin (k + 1) → ℝ → ℝ) :
    FiniteDimensional ℝ (restrictedMomentSpan T) :=
  (Submodule.fg_iff_finiteDimensional (restrictedMomentSpan T)).mp
    (((Submodule.fg_iff_finiteDimensional (momentSpan T)).mpr inferInstance).map
      (restrictComplFinSupportUnion T))

/-- Dimension `d = dim F'` of `restrictedMomentSpan T`. -/
noncomputable def restrictedMomentDim (T : Fin (k + 1) → ℝ → ℝ) : ℕ :=
  Module.finrank ℝ (restrictedMomentSpan T)
theorem restrictedMomentDim_def (T : Fin (k + 1) → ℝ → ℝ) :
    restrictedMomentDim T = Module.finrank ℝ (restrictedMomentSpan T) := rfl

/-- When `T 0 ≡ 1`, `1 ≤ restrictedMomentDim T`. -/
theorem one_le_restrictedMomentDim {T : Fin (k + 1) → ℝ → ℝ} (hT0 : ∀ x, T 0 x = 1) :
    1 ≤ restrictedMomentDim T := by
  obtain ⟨x₀, hx₀⟩ := (infinite_compl_finSupportUnion T).nonempty
  have hne : (⟨fun _ ↦ 1, const_mem_restrictedMomentSpan hT0 1⟩ : restrictedMomentSpan T) ≠ 0 :=
    fun h0 ↦ one_ne_zero (congr_fun (congr_arg Subtype.val h0) ⟨x₀, hx₀⟩)
  have : Nontrivial (restrictedMomentSpan T) := ⟨⟨_, 0, hne⟩⟩
  exact Module.finrank_pos

/-- If `g ∈ momentSpan T` vanishes outside `finSupportUnion T ∪ C` for finite `C`, then `g`
vanishes outside `finSupportUnion T`. -/
theorem eq_zero_on_compl_of_eq_zero_on_compl_union {T : Fin (k + 1) → ℝ → ℝ} {C : Set ℝ}
    (hC : C.Finite) {g : ℝ → ℝ} (hg : g ∈ momentSpan T)
    (hzero : ∀ x, x ∉ finSupportUnion T ∪ C → g x = 0) :
    ∀ x, x ∉ finSupportUnion T → g x = 0 := by
  have hfin : (Function.support g).Finite := ((finite_finSupportUnion T).union hC).subset
    fun x hx ↦ by_contra fun hx' ↦ hx (hzero x hx')
  exact fun x hx ↦ apply_eq_zero_of_notMem_finSupportUnion ⟨hg, hfin⟩ hx

/-- Two elements of `restrictedMomentSpan T` agreeing outside a finite set `C` are equal. -/
theorem eq_of_mem_restrictedMomentSpan_of_eq_on_compl_union {T : Fin (k + 1) → ℝ → ℝ} {C : Set ℝ}
    (hC : C.Finite) {f₁ f₂ : ↥(finSupportUnion T)ᶜ → ℝ}
    (hf₁ : f₁ ∈ restrictedMomentSpan T) (hf₂ : f₂ ∈ restrictedMomentSpan T)
    (heq : ∀ (x : ℝ) (hx : x ∉ finSupportUnion T ∪ C),
      f₁ ⟨x, fun hB ↦ hx (Or.inl hB)⟩ = f₂ ⟨x, fun hB ↦ hx (Or.inl hB)⟩) : f₁ = f₂ := by
  obtain ⟨g₁, hg₁, rfl⟩ := mem_restrictedMomentSpan_iff.mp hf₁
  obtain ⟨g₂, hg₂, rfl⟩ := mem_restrictedMomentSpan_iff.mp hf₂
  have hzero := eq_zero_on_compl_of_eq_zero_on_compl_union hC ((momentSpan T).sub_mem hg₁ hg₂)
    fun x hx ↦ sub_eq_zero.mpr (heq x hx)
  exact funext fun ⟨x, hx⟩ ↦ sub_eq_zero.mp (hzero x hx)

/-- Restriction from `restrictedMomentSpan T` to `(finSupportUnion T ∪ C)ᶜ` is injective for every
finite set `C : Set ℝ`. -/
theorem injOn_restrict_compl_union {T : Fin (k + 1) → ℝ → ℝ} {C : Set ℝ} (hC : C.Finite) :
    Set.InjOn
      (LinearMap.funLeft ℝ ℝ
        (Set.inclusion (Set.compl_subset_compl.mpr
          (Set.subset_union_left : finSupportUnion T ⊆ finSupportUnion T ∪ C))))
      (restrictedMomentSpan T) := fun _ hf₁ _ hf₂ h ↦
  eq_of_mem_restrictedMomentSpan_of_eq_on_compl_union hC hf₁ hf₂ fun x hx ↦ congr_fun h ⟨x, hx⟩

/-! ### 3. Evaluation bases on finite-dimensional function spaces and applications -/

private lemma exists_injective_eval_bijective_aux {α : Type*} :
    ∀ (n : ℕ) (W : Submodule ℝ (α → ℝ)) [FiniteDimensional ℝ W], Module.finrank ℝ W = n →
      ∃ y : Fin n → α, Function.Injective y ∧
        Function.Bijective ((LinearMap.pi fun r : Fin n ↦ LinearMap.proj (y r)).comp W.subtype)
  | 0, W, _, hn => by
    have : Subsingleton W := Module.finrank_zero_iff.mp hn
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun _ _ _ ↦ Subsingleton.elim _ _,
      fun v ↦ ⟨0, Subsingleton.elim _ v⟩⟩
  | n + 1, W, _, hn => by
    have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
    obtain ⟨a₀, ha₀⟩ : ∃ a₀ : α, (w₀ : α → ℝ) a₀ ≠ 0 :=
      Function.ne_iff.mp (Subtype.coe_ne_coe.mpr hw₀)
    let ev₀ : W →ₗ[ℝ] ℝ := (LinearMap.proj a₀).comp W.subtype
    have hrange : LinearMap.range ev₀ = ⊤ := eq_top_iff.mpr fun c _ ↦
      ⟨(c / ev₀ w₀) • w₀, by simp [ev₀, div_mul_cancel₀ c ha₀]⟩
    have hker_rank : Module.finrank ℝ (LinearMap.ker ev₀) = n := by
      have h := LinearMap.finrank_range_add_finrank_ker ev₀
      rw [hrange, finrank_top, Module.finrank_self, hn] at h; omega
    let W' : Submodule ℝ (α → ℝ) := (LinearMap.ker ev₀).map W.subtype
    have eK : LinearMap.ker ev₀ ≃ₗ[ℝ] W' :=
      Submodule.equivMapOfInjective W.subtype Subtype.val_injective (LinearMap.ker ev₀)
    have : FiniteDimensional ℝ W' := Module.Finite.equiv eK
    obtain ⟨y', _, hbij'⟩ :=
      exists_injective_eval_bijective_aux n W' (eK.symm.finrank_eq.trans hker_rank)
    let y : Fin (n + 1) → α := Fin.cons a₀ y'
    let L : W →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
      (LinearMap.pi fun r : Fin (n + 1) ↦ LinearMap.proj (y r)).comp W.subtype
    have hinjL : Function.Injective L := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw
      have hwW' : (w : α → ℝ) ∈ W' :=
        Submodule.mem_map_of_mem (by simpa [L, ev₀, y] using congr_fun hw 0)
      have hw' : ((LinearMap.pi fun r : Fin n ↦ LinearMap.proj (y' r)).comp W'.subtype)
          ⟨w.1, hwW'⟩ = 0 := funext fun r ↦ by simpa [L, y] using congr_fun hw r.succ
      have hval : (w : α → ℝ) = 0 :=
        congr_arg Subtype.val (hbij'.1 (hw'.trans (map_zero _).symm))
      exact Subtype.ext hval
    have hsurjL : Function.Surjective L := by
      rw [← LinearMap.range_eq_top]
      have h := LinearMap.finrank_range_add_finrank_ker L
      rw [LinearMap.ker_eq_bot.mpr hinjL, finrank_bot, add_zero, hn] at h
      exact Submodule.eq_top_of_finrank_eq (by rw [h, Module.finrank_fin_fun])
    have hinjy : Function.Injective y := fun r₁ r₂ hyr ↦ by_contra fun hne ↦ by
      classical
      obtain ⟨w, hw⟩ := hsurjL (Pi.single r₁ (1 : ℝ))
      have h1 : L w r₁ = 1 := by simp [hw]
      have h2 : L w r₂ = 0 := by simp [hw, Ne.symm hne]
      have heq : L w r₁ = L w r₂ := by simp [L, hyr]
      linarith
    exact ⟨y, hinjy, hinjL, hsurjL⟩

/-- For any finite-dimensional subspace `W` of `α → ℝ` of dimension `d = Module.finrank ℝ W`,
there exist `d` distinct points `y : Fin d → α` whose evaluation map `W →ₗ[ℝ] (Fin d → ℝ)` is
bijective. -/
theorem exists_injective_eval_bijective {α : Type*} (W : Submodule ℝ (α → ℝ))
    [FiniteDimensional ℝ W] :
    ∃ y : Fin (Module.finrank ℝ W) → α, Function.Injective y ∧
      Function.Bijective ((LinearMap.pi fun r ↦ LinearMap.proj (y r)).comp W.subtype) :=
  exists_injective_eval_bijective_aux (Module.finrank ℝ W) W rfl

/-- For every finite set `C : Set ℝ`, putting `d = restrictedMomentDim T`, there exist `d`
distinct points `y : Fin d → ℝ` outside `finSupportUnion T ∪ C` whose evaluation map is a linear
equivalence `restrictedMomentSpan T ≃ₗ[ℝ] (Fin d → ℝ)`. -/
theorem exists_eval_equiv_compl_union (T : Fin (k + 1) → ℝ → ℝ) {C : Set ℝ} (hC : C.Finite) :
    ∃ (y : Fin (restrictedMomentDim T) → ℝ) (hy : ∀ r, y r ∉ finSupportUnion T ∪ C)
      (e : restrictedMomentSpan T ≃ₗ[ℝ] (Fin (restrictedMomentDim T) → ℝ)),
      Function.Injective y ∧ ∀ (f : restrictedMomentSpan T) (r : Fin (restrictedMomentDim T)),
        e f r = f.1 ⟨y r, fun hB ↦ hy r (Or.inl hB)⟩ := by
  let incl : ↥(finSupportUnion T ∪ C)ᶜ → ↥(finSupportUnion T)ᶜ :=
    Set.inclusion (Set.compl_subset_compl.mpr Set.subset_union_left)
  let resE : (↥(finSupportUnion T)ᶜ → ℝ) →ₗ[ℝ] (↥(finSupportUnion T ∪ C)ᶜ → ℝ) :=
    LinearMap.funLeft ℝ ℝ incl
  let W : Submodule ℝ (↥(finSupportUnion T ∪ C)ᶜ → ℝ) := (restrictedMomentSpan T).map resE
  let eW : restrictedMomentSpan T ≃ₗ[ℝ] W :=
    LinearEquiv.ofBijective (resE.restrict (p := restrictedMomentSpan T) (q := W)
      fun _ hf ↦ Submodule.mem_map_of_mem hf)
      ⟨fun f₁ f₂ h ↦ Subtype.ext (injOn_restrict_compl_union hC f₁.2 f₂.2
        (congr_arg Subtype.val h)), fun ⟨_, g, hg, hgf⟩ ↦ ⟨⟨g, hg⟩, Subtype.ext hgf⟩⟩
  have : FiniteDimensional ℝ W := Module.Finite.equiv eW
  have hdim : Module.finrank ℝ W = restrictedMomentDim T := eW.symm.finrank_eq
  obtain ⟨z, hz_inj, hz_bij⟩ := exists_injective_eval_bijective_aux (restrictedMomentDim T) W hdim
  let eZ : W ≃ₗ[ℝ] (Fin (restrictedMomentDim T) → ℝ) :=
    LinearEquiv.ofBijective ((LinearMap.pi fun r ↦ LinearMap.proj (z r)).comp W.subtype) hz_bij
  exact ⟨fun r ↦ (z r).1, fun r ↦ (z r).2, eW.trans eZ,
    fun _ _ hr ↦ hz_inj (Subtype.ext hr), fun _ _ ↦ rfl⟩

section EvalFinite
variable {m : ℕ} {T : Fin (k + 1) → ℝ → ℝ} {X : Finset ℝ} {y : Fin m → ℝ}

/-- When `X` is disjoint from `finSupportUnion T` and contains `y r` for all `r`, evaluation at
`y` restricts to a linear equivalence `finiteMomentSpan T X ≃ₗ[ℝ] (Fin m → ℝ)`. -/
noncomputable def evalFiniteMomentSpanEquiv (hX : ∀ x ∈ X, x ∉ finSupportUnion T)
    (hy : ∀ r, y r ∈ X) (e : restrictedMomentSpan T ≃ₗ[ℝ] (Fin m → ℝ))
    (he : ∀ (f : restrictedMomentSpan T) (r : Fin m), e f r = f.1 ⟨y r, hX (y r) (hy r)⟩) :
    finiteMomentSpan T X ≃ₗ[ℝ] (Fin m → ℝ) :=
  let ev : finiteMomentSpan T X →ₗ[ℝ] (Fin m → ℝ) :=
    (LinearMap.pi fun r ↦ LinearMap.proj ⟨y r, hy r⟩).comp (finiteMomentSpan T X).subtype
  LinearEquiv.ofBijective ev (by
    let resX : restrictedMomentSpan T →ₗ[ℝ] finiteMomentSpan T X :=
      { toFun := fun f ↦ ⟨fun x ↦ f.1 ⟨x.1, hX x.1 x.2⟩, by
          obtain ⟨g, hg, hgf⟩ := mem_restrictedMomentSpan_iff.mp f.2
          exact mem_finiteMomentSpan_iff_exists_mem_momentSpan.mpr
            ⟨g, hg, funext fun x ↦ congr_fun hgf ⟨x.1, hX x.1 x.2⟩⟩⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hresX_surj : Function.Surjective resX := fun ⟨g, hg⟩ ↦ by
      obtain ⟨G, hG, rfl⟩ := mem_finiteMomentSpan_iff_exists_mem_momentSpan.mp hg
      exact ⟨⟨restrictComplFinSupportUnion T G,
        restrictComplFinSupportUnion_mem_restrictedMomentSpan hG⟩, rfl⟩
    have hcomp_bij : Function.Bijective (ev.comp resX) := by
      have hcomp : ev.comp resX = e.toLinearMap :=
        LinearMap.ext fun f ↦ funext fun r ↦ (he f r).symm
      exact hcomp ▸ e.bijective
    refine ⟨fun g₁ g₂ h ↦ ?_, fun v ↦ let ⟨f, hf⟩ := hcomp_bij.2 v; ⟨resX f, hf⟩⟩
    obtain ⟨f₁, rfl⟩ := hresX_surj g₁; obtain ⟨f₂, rfl⟩ := hresX_surj g₂
    exact congr_arg resX (hcomp_bij.1 h))

/-- Evaluating `evalFiniteMomentSpanEquiv` at `(g, r)` returns `g(y_r)`. -/
@[grind =] theorem evalFiniteMomentSpanEquiv_apply (hX : ∀ x ∈ X, x ∉ finSupportUnion T)
    (hy : ∀ r, y r ∈ X) (e : restrictedMomentSpan T ≃ₗ[ℝ] (Fin m → ℝ))
    (he : ∀ (f : restrictedMomentSpan T) (r : Fin m), e f r = f.1 ⟨y r, hX (y r) (hy r)⟩)
    (g : finiteMomentSpan T X) (r : Fin m) :
    evalFiniteMomentSpanEquiv hX hy e he g r = g.1 ⟨y r, hy r⟩ := rfl

/-- Under the hypotheses of `evalFiniteMomentSpanEquiv`, `finiteMomentSpan T X` has dimension
`restrictedMomentDim T`. -/
theorem finrank_finiteMomentSpan_eq (hX : ∀ x ∈ X, x ∉ finSupportUnion T) (hy : ∀ r, y r ∈ X)
    (e : restrictedMomentSpan T ≃ₗ[ℝ] (Fin m → ℝ))
    (he : ∀ (f : restrictedMomentSpan T) (r : Fin m), e f r = f.1 ⟨y r, hX (y r) (hy r)⟩) :
    Module.finrank ℝ (finiteMomentSpan T X) = restrictedMomentDim T :=
  ((evalFiniteMomentSpanEquiv hX hy e he).trans e.symm).finrank_eq

/-- Under the hypotheses of `evalFiniteMomentSpanEquiv`, any `g ∈ finiteMomentSpan T X` vanishing
at every `y r` is `0`. -/
theorem eq_zero_of_mem_finiteMomentSpan_of_eval_eq_zero (hX : ∀ x ∈ X, x ∉ finSupportUnion T)
    (hy : ∀ r, y r ∈ X) (e : restrictedMomentSpan T ≃ₗ[ℝ] (Fin m → ℝ))
    (he : ∀ (f : restrictedMomentSpan T) (r : Fin m), e f r = f.1 ⟨y r, hX (y r) (hy r)⟩)
    {g : ↥(X : Set ℝ) → ℝ} (hg : g ∈ finiteMomentSpan T X)
    (hzero : ∀ r : Fin m, g ⟨y r, hy r⟩ = 0) : g = 0 := by
  let eX := evalFiniteMomentSpanEquiv hX hy e he
  have h0 : eX ⟨g, hg⟩ = 0 := funext hzero
  exact congr_arg Subtype.val (eX.injective (h0.trans (map_zero eX).symm))

/-- Under the hypotheses of `evalFiniteMomentSpanEquiv`, for every `v : Fin m → ℝ` there exists a
unique `g ∈ finiteMomentSpan T X` taking value `v r` at each `y r`. -/
theorem existsUnique_mem_finiteMomentSpan_eval_eq (hX : ∀ x ∈ X, x ∉ finSupportUnion T)
    (hy : ∀ r, y r ∈ X) (e : restrictedMomentSpan T ≃ₗ[ℝ] (Fin m → ℝ))
    (he : ∀ (f : restrictedMomentSpan T) (r : Fin m), e f r = f.1 ⟨y r, hX (y r) (hy r)⟩)
    (v : Fin m → ℝ) : ∃! g : finiteMomentSpan T X, ∀ r : Fin m, g.1 ⟨y r, hy r⟩ = v r := by
  let eX := evalFiniteMomentSpanEquiv hX hy e he
  refine ⟨eX.symm v, fun r ↦ ?_, fun g hg ↦ ?_⟩
  · change eX (eX.symm v) r = v r; simp
  · apply eX.injective; rw [LinearEquiv.apply_symm_apply]; exact funext hg

end EvalFinite

/-! ### 4. Characterization of dimension one and fiber-cardinality consequences -/

/-- Assuming `T 0 ≡ 1`, `restrictedMomentDim T = 1` if and only if every coordinate function `T j`
is constant outside `finSupportUnion T`. -/
theorem restrictedMomentDim_eq_one_iff {T : Fin (k + 1) → ℝ → ℝ} (hT0 : ∀ x, T 0 x = 1) :
    restrictedMomentDim T = 1 ↔
      ∀ j : Fin (k + 1), ∃ c : ℝ, ∀ x ∉ finSupportUnion T, T j x = c := by
  let u₀ : restrictedMomentSpan T := ⟨fun _ ↦ 1, const_mem_restrictedMomentSpan hT0 1⟩
  obtain ⟨x₀, hx₀⟩ := (infinite_compl_finSupportUnion T).nonempty
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ one_ne_zero (congr_fun (congr_arg Subtype.val h0) ⟨x₀, hx₀⟩)
  have hspan_rank : Module.finrank ℝ (Submodule.span ℝ ({u₀} : Set (restrictedMomentSpan T))) = 1 :=
    finrank_span_singleton hu₀_ne
  refine ⟨fun hdim j ↦ ?_, fun hconst ↦ ?_⟩
  · have htop : Submodule.span ℝ ({u₀} : Set (restrictedMomentSpan T)) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (hspan_rank.trans hdim.symm)
    let tj : restrictedMomentSpan T := ⟨restrictComplFinSupportUnion T (T j),
      restrictComplFinSupportUnion_mem_restrictedMomentSpan (moment_mem_momentSpan T j)⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (htop.symm ▸ Submodule.mem_top : tj ∈ _)
    exact ⟨c, fun x hx ↦ by simpa [tj, u₀] using congr_fun (congr_arg Subtype.val hc.symm) ⟨x, hx⟩⟩
  · rw [restrictedMomentDim_def, ← hspan_rank]
    have htop : Submodule.span ℝ ({u₀} : Set (restrictedMomentSpan T)) = ⊤ := by
      rw [eq_top_iff]; rintro ⟨f, hf⟩ _
      obtain ⟨g, hg, rfl⟩ := mem_restrictedMomentSpan_iff.mp hf
      obtain ⟨θ, rfl⟩ := mem_momentSpan_iff.mp hg
      choose c hc using hconst
      exact Submodule.mem_span_singleton.mpr
        ⟨∑ j, θ j * c j, by ext ⟨x, hx⟩; simp [u₀, hc _ x hx]⟩
    rw [htop]; exact (finrank_top ℝ _).symm

/-- If `T 0 ≡ 1` and `T j.succ` is non-constant outside `finSupportUnion T`, then for every finite
`C : Set ℝ` there exist two points outside `finSupportUnion T ∪ C` with distinct `T j.succ`. -/
theorem exists_ne_on_compl_union_of_not_const {T : Fin (k + 1) → ℝ → ℝ} (hT0 : ∀ x, T 0 x = 1)
    {j : Fin k} (hj : ¬ ∃ c : ℝ, ∀ x ∉ finSupportUnion T, T j.succ x = c) {C : Set ℝ}
    (hC : C.Finite) : ∃ y₁ y₂ : ℝ,
      y₁ ∉ finSupportUnion T ∪ C ∧ y₂ ∉ finSupportUnion T ∪ C ∧ T j.succ y₁ ≠ T j.succ y₂ := by
  have hinf : (finSupportUnion T ∪ C)ᶜ.Infinite := by
    rw [Set.compl_eq_univ_sdiff]
    exact Set.Infinite.sdiff Set.infinite_univ ((finite_finSupportUnion T).union hC)
  obtain ⟨y₁, hy₁⟩ := hinf.nonempty; by_contra! hall
  have hg : (fun z ↦ T j.succ z - T j.succ y₁ * T 0 z) ∈ momentSpan T :=
    (momentSpan T).sub_mem (moment_mem_momentSpan T j.succ)
      ((momentSpan T).smul_mem (T j.succ y₁) (moment_mem_momentSpan T 0))
  have hcompl := eq_zero_on_compl_of_eq_zero_on_compl_union hC hg
    fun x hx ↦ by simp [hT0 x, (hall y₁ x hy₁ hx).symm]
  exact hj ⟨T j.succ y₁, fun x hx ↦ sub_eq_zero.mp (by simpa [hT0 x] using hcompl x hx)⟩

/-- If `T 0 ≡ 1`, `T j.succ` is non-constant outside `finSupportUnion T`, and evaluation at `y` is
a linear equivalence on `restrictedMomentSpan T`, then `T j.succ (y κ) < T j.succ (y Λ)` for some
`κ, Λ`. -/
theorem exists_lt_of_eval_equiv {m : ℕ} {T : Fin (k + 1) → ℝ → ℝ} (hT0 : ∀ x, T 0 x = 1)
    {j : Fin k} (hj : ¬ ∃ c : ℝ, ∀ x ∉ finSupportUnion T, T j.succ x = c)
    {y : Fin m → ℝ} (hy : ∀ r, y r ∉ finSupportUnion T)
    (e : restrictedMomentSpan T ≃ₗ[ℝ] (Fin m → ℝ))
    (he : ∀ (f : restrictedMomentSpan T) (r : Fin m), e f r = f.1 ⟨y r, hy r⟩) :
    ∃ κ Λ : Fin m, T j.succ (y κ) < T j.succ (y Λ) := by
  have hm : 0 < m := by
    have h1 := one_le_restrictedMomentDim hT0
    have heq : restrictedMomentDim T = m := by
      rw [restrictedMomentDim_def, e.finrank_eq, Module.finrank_fin_fun]
    omega
  let r₀ : Fin m := ⟨0, hm⟩; let c := T j.succ (y r₀)
  let g : ℝ → ℝ := fun x ↦ T j.succ x - c * T 0 x
  let f : restrictedMomentSpan T := ⟨restrictComplFinSupportUnion T g,
    restrictComplFinSupportUnion_mem_restrictedMomentSpan
      ((momentSpan T).sub_mem (moment_mem_momentSpan T j.succ)
        ((momentSpan T).smul_mem c (moment_mem_momentSpan T 0)))⟩
  have hf_ne : f ≠ 0 := fun hf0 ↦ hj ⟨c, fun x hx ↦ by
    have h0 : g x = 0 := congr_fun (congr_arg Subtype.val hf0) ⟨x, hx⟩
    exact sub_eq_zero.mp (by simpa [g, hT0 x] using h0)⟩
  obtain ⟨r₁, hr₁⟩ := Function.ne_iff.mp fun h : e f = 0 ↦
    hf_ne (e.injective (h.trans (map_zero e).symm))
  have hne : T j.succ (y r₁) ≠ c :=
    sub_ne_zero.mp (by rw [he f r₁] at hr₁; simpa [f, g, hT0 (y r₁)] using hr₁)
  exact (lt_or_gt_of_ne hne).elim (fun h ↦ ⟨r₁, r₀, h⟩) (fun h ↦ ⟨r₀, r₁, h⟩)

/-- If `T` is free and every value of `nonconstMoments T` is attained at most twice on `ℝ`, then
`2 ≤ restrictedMomentDim T`. -/
theorem two_le_restrictedMomentDim_of_atMostTwo {T : Fin (k + 1) → ℝ → ℝ}
    (hT : IsFreeMomentFamily T)
    (hfiber : ∀ V : Fin k → ℝ, ¬ ∃ x₁ x₂ x₃ : ℝ, x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
      nonconstMoments T x₁ = V ∧ nonconstMoments T x₂ = V ∧ nonconstMoments T x₃ = V) :
    2 ≤ restrictedMomentDim T := by
  have h1 := one_le_restrictedMomentDim hT.apply_zero; by_contra hlt
  have hconst := (restrictedMomentDim_eq_one_iff hT.apply_zero).mp (by omega)
  choose c hc using fun j : Fin k ↦ hconst j.succ
  have hinf₁ := infinite_compl_finSupportUnion T; obtain ⟨x₁, hx₁⟩ := hinf₁.nonempty
  have hinf₂ := hinf₁.sdiff (Set.finite_singleton x₁); obtain ⟨x₂, hx₂, hx₂₁⟩ := hinf₂.nonempty
  obtain ⟨x₃, ⟨hx₃, hx₃₁⟩, hx₃₂⟩ := (hinf₂.sdiff (Set.finite_singleton x₂)).nonempty
  exact hfiber c ⟨x₁, x₂, x₃, Ne.symm (Set.notMem_singleton_iff.mp hx₂₁),
    Ne.symm (Set.notMem_singleton_iff.mp hx₃₁), Ne.symm (Set.notMem_singleton_iff.mp hx₃₂),
    funext fun j ↦ hc j x₁ hx₁, funext fun j ↦ hc j x₂ hx₂, funext fun j ↦ hc j x₃ hx₃⟩

/-- If `T` is free and every value of `nonconstMoments T` is attained at most twice on `ℝ`, then
`2 ≤ restrictedMomentDim T` and some `T j.succ` is non-constant outside `finSupportUnion T ∪ C`
for every finite `C : Set ℝ`. -/
theorem restrictedMomentDim_and_exists_ne_of_atMostTwo {T : Fin (k + 1) → ℝ → ℝ}
    (hT : IsFreeMomentFamily T)
    (hfiber : ∀ V : Fin k → ℝ, ¬ ∃ x₁ x₂ x₃ : ℝ, x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
      nonconstMoments T x₁ = V ∧ nonconstMoments T x₂ = V ∧ nonconstMoments T x₃ = V) :
    2 ≤ restrictedMomentDim T ∧ ∃ j : Fin k, ∀ C : Set ℝ, C.Finite →
      ∃ y₁ y₂ : ℝ, y₁ ∉ finSupportUnion T ∪ C ∧ y₂ ∉ finSupportUnion T ∪ C ∧
        T j.succ y₁ ≠ T j.succ y₂ := by
  have h2 := two_le_restrictedMomentDim_of_atMostTwo hT hfiber
  have hnotall := mt (restrictedMomentDim_eq_one_iff hT.apply_zero).mpr (by omega)
  rw [Fin.forall_fin_succ] at hnotall; push Not at hnotall
  obtain ⟨j, hj⟩ := hnotall ⟨1, fun x _ ↦ hT.apply_zero x⟩
  exact ⟨h2, j, fun _ hC ↦ exists_ne_on_compl_union_of_not_const hT.apply_zero
    (by push Not; exact hj) hC⟩

/-! ### 5. Concrete free moment families -/

private lemma monomial_coeffs_eq_zero :
    ∀ (m : ℕ) (g : Fin m → ℝ), (∀ x : ℝ, ∑ j : Fin m, g j * x ^ (j : ℕ) = 0) → g = 0
  | 0, g, _ => funext fun j ↦ Fin.elim0 j
  | m + 1, g, h => by
    have hcancel : ∀ x : ℝ,
        ∑ i : Fin m, (g i.castSucc * ((2 : ℝ) ^ m - (2 : ℝ) ^ (i : ℕ))) * x ^ (i : ℕ) = 0 := by
      intro x; have hx := h x; have h2x := h (2 * x)
      rw [Fin.sum_univ_castSucc] at hx h2x; simp only [Fin.val_castSucc, Fin.val_last] at hx h2x
      have hcomb : (2 : ℝ) ^ m *
          ((∑ i : Fin m, g i.castSucc * x ^ (i : ℕ)) + g (Fin.last m) * x ^ m) -
          ((∑ i : Fin m, g i.castSucc * (2 * x) ^ (i : ℕ)) + g (Fin.last m) * (2 * x) ^ m) = 0 := by
        rw [hx, h2x, mul_zero, sub_zero]
      have hterm : ∑ i : Fin m,
          (g i.castSucc * ((2 : ℝ) ^ m - (2 : ℝ) ^ (i : ℕ))) * x ^ (i : ℕ) =
          (2 : ℝ) ^ m * (∑ i : Fin m, g i.castSucc * x ^ (i : ℕ)) -
            ∑ i : Fin m, g i.castSucc * (2 * x) ^ (i : ℕ) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow]; ring
      have hlast : (2 : ℝ) ^ m * (g (Fin.last m) * x ^ m) = g (Fin.last m) * (2 * x) ^ m := by
        rw [mul_pow]; ring
      linarith
    have hzero_prev := monomial_coeffs_eq_zero m
      (fun i : Fin m ↦ g i.castSucc * ((2 : ℝ) ^ m - (2 : ℝ) ^ (i : ℕ))) hcancel
    have hcast : ∀ i : Fin m, g i.castSucc = 0 := fun i ↦
      (mul_eq_zero.mp (congr_fun hzero_prev i)).resolve_right
        (sub_ne_zero.mpr (ne_of_gt (pow_lt_pow_right₀ (by norm_num) i.isLt)))
    have hlast0 : g (Fin.last m) = 0 := by
      have h1 := h 1; rw [Fin.sum_univ_castSucc] at h1; simpa [hcast] using h1
    exact funext fun j ↦ Fin.lastCases hlast0 hcast j

/-- The polynomial moment family `(1, x, x^2, …, x^k)` on `ℝ` is a free moment family. -/
theorem isFreeMomentFamily_monomials (k : ℕ) :
    IsFreeMomentFamily (fun (j : Fin (k + 1)) (x : ℝ) ↦ x ^ (j : ℕ)) :=
  ⟨fun x ↦ pow_zero x, Fintype.linearIndependent_iff.mpr fun g hg ↦
    congr_fun (monomial_coeffs_eq_zero (k + 1) g fun x ↦ by simpa using congr_fun hg x)⟩

/-- The affine moment family `(1, x)` on `ℝ` (`k = 1`) is a free moment family. -/
theorem isFreeMomentFamily_affine : IsFreeMomentFamily ![fun _ : ℝ ↦ 1, fun x : ℝ ↦ x] := by
  have heq : (![fun _ : ℝ ↦ 1, fun x : ℝ ↦ x] : Fin 2 → ℝ → ℝ) =
      fun (j : Fin 2) (x : ℝ) ↦ x ^ (j : ℕ) := by
    ext j x; refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun i' ↦ Fin.elim0 i') i) j <;> simp
  exact heq ▸ isFreeMomentFamily_monomials 1

end Papers.arxiv_2610_21872

module

public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import Mathlib.Data.Nat.Choose.Multinomial

import PaperLib.Combinatorics.Ramsey.InfiniteRamsey
import Mathlib.Data.Finset.Sort

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Le Houérou, Ludovic Patey,
   "Partition theorems for Ketonen-Solovay largeness: Hardy-like version", arXiv:2602.08778,
   https://arxiv.org/abs/2602.08778. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Combinatorial Definitions, Functional Sparsity, and Finite Ramsey Bounds (`arxiv-2602.08778`)

Formalization under standard Lean axioms of the functional sparsity, $\omega$-$g$-largeness,
finite multicolor Ramsey number bounds, and Ramsey-theoretic combinatorial statements ($\RT^n_k$,
transitivity, fallowness, $\fEM_k$, $\trRT^2_k$, and $\ADS$) from Section 3 of
Quentin Le Houérou and Ludovic Patey, *Partition theorems for Ketonen–Solovay largeness:
Hardy-like version* (`arXiv:2602.08778`).
-/

@[expose] public section

namespace Papers.arxiv_2602_08778

/-! ### 1. Functional Sparsity and $\omega$-$g$-Largeness -/

section SparsityAndLargeness

/-- A finite set `X : Finset ℕ` is $g$-sparse if `g x < y` for every `x < y` in `X`. -/
def IsFunSparse (g : ℕ → ℕ) (X : Finset ℕ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x < y → g x < y

/-- Definitional unfolding of `IsFunSparse`. -/
theorem isFunSparse_def (g : ℕ → ℕ) (X : Finset ℕ) :
    IsFunSparse g X = ∀ x ∈ X, ∀ y ∈ X, x < y → g x < y := rfl

/-- Simplification characterization of `IsFunSparse`. -/
@[simp, grind =]
theorem isFunSparse_iff {g : ℕ → ℕ} {X : Finset ℕ} :
    IsFunSparse g X ↔ ∀ x ∈ X, ∀ y ∈ X, x < y → g x < y := Iff.rfl

/-- The empty set is $g$-sparse. -/
theorem isFunSparse_empty (g : ℕ → ℕ) : IsFunSparse g ∅ := by simp

/-- Every singleton set is $g$-sparse. -/
theorem isFunSparse_singleton (g : ℕ → ℕ) (x : ℕ) : IsFunSparse g {x} := by simp

/-- Any subset of a $g$-sparse finite set is $g$-sparse. -/
theorem IsFunSparse.subset {g : ℕ → ℕ} {X Y : Finset ℕ}
    (hY : IsFunSparse g Y) (hXY : X ⊆ Y) : IsFunSparse g X :=
  fun x hx y hy hxy ↦ hY x (hXY hx) y (hXY hy) hxy

/-- Pointwise smaller functions preserve functional sparsity. -/
theorem IsFunSparse.mono {g₁ g₂ : ℕ → ℕ} {X : Finset ℕ}
    (h₂ : IsFunSparse g₂ X) (hg : ∀ x ∈ X, g₁ x ≤ g₂ x) : IsFunSparse g₁ X :=
  fun x hx y hy hxy ↦ lt_of_le_of_lt (hg x hx) (h₂ x hx y hy hxy)

/-- If `X` is $g$-sparse and `x ∈ X`, any nonempty `Y ⊆ X` strictly above `x` has
`g x + 1 ≤ Y.min' hne`. -/
theorem IsFunSparse.succ_le_min' {g : ℕ → ℕ} {X : Finset ℕ} (h : IsFunSparse g X)
    {x : ℕ} (hx : x ∈ X) {Y : Finset ℕ} (hY : Y ⊆ X) (hne : Y.Nonempty)
    (hlt : ∀ y ∈ Y, x < y) : g x + 1 ≤ Y.min' hne :=
  Nat.succ_le_of_lt (h x hx (Y.min' hne) (hY (Y.min'_mem hne)) (hlt _ (Y.min'_mem hne)))

/-- A finite set `X : Finset ℕ` is $\omega$-$g$-large if `X` is nonempty and `g (min X) < |X|`. -/
def IsOmegaGLarge (g : ℕ → ℕ) (X : Finset ℕ) : Prop :=
  ∃ hX : X.Nonempty, g (X.min' hX) < X.card

/-- Definitional unfolding of `IsOmegaGLarge`. -/
theorem isOmegaGLarge_def (g : ℕ → ℕ) (X : Finset ℕ) :
    IsOmegaGLarge g X = ∃ hX : X.Nonempty, g (X.min' hX) < X.card := rfl

/-- Simplification characterization of `IsOmegaGLarge`. -/
@[simp, grind =]
theorem isOmegaGLarge_iff {g : ℕ → ℕ} {X : Finset ℕ} :
    IsOmegaGLarge g X ↔ ∃ hX : X.Nonempty, g (X.min' hX) < X.card := Iff.rfl

/-- The empty set is not $\omega$-$g$-large. -/
theorem not_isOmegaGLarge_empty (g : ℕ → ℕ) : ¬ IsOmegaGLarge g ∅ := by simp

/-- Pointwise smaller functions preserve $\omega$-$g$-largeness. -/
theorem IsOmegaGLarge.mono {g₁ g₂ : ℕ → ℕ} {X : Finset ℕ}
    (h₂ : IsOmegaGLarge g₂ X) (hg : ∀ x ∈ X, g₁ x ≤ g₂ x) : IsOmegaGLarge g₁ X := by
  obtain ⟨hX, hlt⟩ := h₂
  exact ⟨hX, lt_of_le_of_lt (hg _ (X.min'_mem hX)) hlt⟩

end SparsityAndLargeness

/-! ### 2. Combinatorial Ramsey, Transitivity, and Fallowness Definitions -/

section RamseyCombinatorialDefs

/-- A finite set `H : Finset ℕ` is $f$-homogeneous for `f : [ℕ]^n → Fin k`. -/
def IsHomogeneous (n k : ℕ) (f : {e : Finset ℕ // e.card = n} → Fin k) (H : Finset ℕ) : Prop :=
  ∃ c : Fin k, ∀ e : {e : Finset ℕ // e.card = n}, e.1 ⊆ H → f e = c

/-- Simplification characterization of `IsHomogeneous`. -/
@[simp, grind =]
theorem isHomogeneous_iff {n k : ℕ} {f : {e : Finset ℕ // e.card = n} → Fin k} {H : Finset ℕ} :
    IsHomogeneous n k f H ↔ ∃ c : Fin k, ∀ e : {e : Finset ℕ // e.card = n}, e.1 ⊆ H → f e = c :=
  Iff.rfl

/-- Subset monotonicity for `IsHomogeneous`. -/
theorem IsHomogeneous.subset {n k : ℕ} {f : {e : Finset ℕ // e.card = n} → Fin k}
    {H₁ H₂ : Finset ℕ} (hH₂ : IsHomogeneous n k f H₂) (hsub : H₁ ⊆ H₂) :
    IsHomogeneous n k f H₁ := by
  obtain ⟨c, hc⟩ := hH₂; exact ⟨c, fun e he ↦ hc e (he.trans hsub)⟩

/-- A finite set `H : Finset ℕ` is $f$-homogeneous for an ordered pair coloring `f`. -/
def IsPairHomogeneous {k : ℕ} (f : ℕ → ℕ → Fin k) (H : Finset ℕ) : Prop :=
  ∃ c : Fin k, ∀ x ∈ H, ∀ y ∈ H, x < y → f x y = c

/-- Simplification characterization of `IsPairHomogeneous`. -/
@[simp, grind =]
theorem isPairHomogeneous_iff {k : ℕ} {f : ℕ → ℕ → Fin k} {H : Finset ℕ} :
    IsPairHomogeneous f H ↔ ∃ c : Fin k, ∀ x ∈ H, ∀ y ∈ H, x < y → f x y = c := Iff.rfl

/-- Subset monotonicity for `IsPairHomogeneous`. -/
theorem IsPairHomogeneous.subset {k : ℕ} {f : ℕ → ℕ → Fin k} {H₁ H₂ : Finset ℕ}
    (hH₂ : IsPairHomogeneous f H₂) (hsub : H₁ ⊆ H₂) : IsPairHomogeneous f H₁ := by
  obtain ⟨c, hc⟩ := hH₂; exact ⟨c, fun x hx y hy hxy ↦ hc x (hsub hx) y (hsub hy) hxy⟩

/-- A set `H : Set ℕ` is $f$-homogeneous for `f : [ℕ]^n → Fin k`. -/
def IsInfHomogeneous (n k : ℕ) (f : {e : Finset ℕ // e.card = n} → Fin k) (H : Set ℕ) : Prop :=
  ∃ c : Fin k, ∀ e : {e : Finset ℕ // e.card = n}, (e.1 : Set ℕ) ⊆ H → f e = c

/-- Simplification characterization of `IsInfHomogeneous`. -/
@[simp, grind =]
theorem isInfHomogeneous_iff {n k : ℕ} {f : {e : Finset ℕ // e.card = n} → Fin k} {H : Set ℕ} :
    IsInfHomogeneous n k f H ↔ ∃ c : Fin k, ∀ e : {e : Finset ℕ // e.card = n},
      (e.1 : Set ℕ) ⊆ H → f e = c := Iff.rfl

/-- A set `H : Set ℕ` is $f$-homogeneous for an ordered pair coloring `f`. -/
def IsInfPairHomogeneous {k : ℕ} (f : ℕ → ℕ → Fin k) (H : Set ℕ) : Prop :=
  ∃ c : Fin k, ∀ x ∈ H, ∀ y ∈ H, x < y → f x y = c

/-- Simplification characterization of `IsInfPairHomogeneous`. -/
@[simp, grind =]
theorem isInfPairHomogeneous_iff {k : ℕ} {f : ℕ → ℕ → Fin k} {H : Set ℕ} :
    IsInfPairHomogeneous f H ↔ ∃ c : Fin k, ∀ x ∈ H, ∀ y ∈ H, x < y → f x y = c := Iff.rfl

/-- Infinite Ramsey's theorem $\RT^n_k$: every `k`-coloring of `n`-element subsets of `ℕ` admits
an infinite homogeneous subset `H : Set ℕ`. -/
theorem ramsey_infinite (n k : ℕ) (f : {e : Finset ℕ // e.card = n} → Fin k) :
    ∃ H : Set ℕ, H.Infinite ∧ IsInfHomogeneous n k f H := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Fin.elim0 (f ⟨Finset.range n, Finset.card_range n⟩)
  · have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    obtain ⟨H, c, hHinf, hHmono⟩ := Finset.exists_infinite_isUniformMono_univ n f
    refine ⟨H, hHinf, c, fun e he ↦ ?_⟩
    exact (Finset.forall_subset_isUniformMono_iff.mp hHmono) e.1 e.2
      (Finset.mem_kSubsets.mpr ⟨he, e.2⟩)

/-- A set `H : Set ℕ` is $f$-transitive if `f x y = f y z → f x y = f x z` for `x < y < z`
in `H`. -/
def IsTransitiveOn {k : ℕ} (f : ℕ → ℕ → Fin k) (H : Set ℕ) : Prop :=
  ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x < y → y < z → f x y = f y z → f x y = f x z

/-- Simplification characterization of `IsTransitiveOn`. -/
@[simp, grind =]
theorem isTransitiveOn_iff {k : ℕ} {f : ℕ → ℕ → Fin k} {H : Set ℕ} :
    IsTransitiveOn f H ↔
      ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x < y → y < z → f x y = f y z → f x y = f x z := Iff.rfl

/-- Subset monotonicity for `IsTransitiveOn`. -/
theorem IsTransitiveOn.mono {k : ℕ} {f : ℕ → ℕ → Fin k} {H₁ H₂ : Set ℕ}
    (hH₂ : IsTransitiveOn f H₂) (hsub : H₁ ⊆ H₂) : IsTransitiveOn f H₁ :=
  fun x hx y hy z hz hxy hyz heq ↦ hH₂ x (hsub hx) y (hsub hy) z (hsub hz) hxy hyz heq

/-- A finite set `H : Finset ℕ` is $f$-transitive. -/
def IsFinsetTransitiveOn {k : ℕ} (f : ℕ → ℕ → Fin k) (H : Finset ℕ) : Prop :=
  ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x < y → y < z → f x y = f y z → f x y = f x z

/-- Simplification characterization of `IsFinsetTransitiveOn`. -/
@[simp, grind =]
theorem isFinsetTransitiveOn_iff {k : ℕ} {f : ℕ → ℕ → Fin k} {H : Finset ℕ} :
    IsFinsetTransitiveOn f H ↔
      ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x < y → y < z → f x y = f y z → f x y = f x z := Iff.rfl

/-- Subset monotonicity for `IsFinsetTransitiveOn`. -/
theorem IsFinsetTransitiveOn.subset {k : ℕ} {f : ℕ → ℕ → Fin k} {H₁ H₂ : Finset ℕ}
    (hH₂ : IsFinsetTransitiveOn f H₂) (hsub : H₁ ⊆ H₂) : IsFinsetTransitiveOn f H₁ :=
  fun x hx y hy z hz hxy hyz heq ↦ hH₂ x (hsub hx) y (hsub hy) z (hsub hz) hxy hyz heq

/-- Every pair-homogeneous finite set is $f$-transitive. -/
theorem IsPairHomogeneous.isFinsetTransitiveOn {k : ℕ} {f : ℕ → ℕ → Fin k} {H : Finset ℕ}
    (hH : IsPairHomogeneous f H) : IsFinsetTransitiveOn f H := by
  obtain ⟨c, hc⟩ := hH
  intro x hx y hy z hz hxy hyz _
  rw [hc x hx y hy hxy, hc x hx z hz (lt_trans hxy hyz)]

/-- A set `H : Set ℕ` is $f$-fallow if `f x z ∈ {f x y, f y z}` for all `x < y < z` in `H`. -/
def IsFallowOn {k : ℕ} (f : ℕ → ℕ → Fin k) (H : Set ℕ) : Prop :=
  ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x < y → y < z → f x z = f x y ∨ f x z = f y z

/-- Simplification characterization of `IsFallowOn`. -/
@[simp, grind =]
theorem isFallowOn_iff {k : ℕ} {f : ℕ → ℕ → Fin k} {H : Set ℕ} :
    IsFallowOn f H ↔
      ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x < y → y < z → f x z = f x y ∨ f x z = f y z := Iff.rfl

/-- Subset monotonicity for `IsFallowOn`. -/
theorem IsFallowOn.mono {k : ℕ} {f : ℕ → ℕ → Fin k} {H₁ H₂ : Set ℕ}
    (hH₂ : IsFallowOn f H₂) (hsub : H₁ ⊆ H₂) : IsFallowOn f H₁ :=
  fun x hx y hy z hz hxy hyz ↦ hH₂ x (hsub hx) y (hsub hy) z (hsub hz) hxy hyz

/-- Every $f$-fallow set is $f$-transitive. -/
theorem IsFallowOn.isTransitiveOn {k : ℕ} {f : ℕ → ℕ → Fin k} {H : Set ℕ}
    (hH : IsFallowOn f H) : IsTransitiveOn f H := by
  intro x hx y hy z hz hxy hyz heq
  rcases hH x hx y hy z hz hxy hyz with h1 | h2
  · exact h1.symm
  · exact heq.trans h2.symm

/-- A finite set `H : Finset ℕ` is $f$-fallow. -/
def IsFinsetFallowOn {k : ℕ} (f : ℕ → ℕ → Fin k) (H : Finset ℕ) : Prop :=
  ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x < y → y < z → f x z = f x y ∨ f x z = f y z

/-- Simplification characterization of `IsFinsetFallowOn`. -/
@[simp, grind =]
theorem isFinsetFallowOn_iff {k : ℕ} {f : ℕ → ℕ → Fin k} {H : Finset ℕ} :
    IsFinsetFallowOn f H ↔
      ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x < y → y < z → f x z = f x y ∨ f x z = f y z := Iff.rfl

/-- Subset monotonicity for `IsFinsetFallowOn`. -/
theorem IsFinsetFallowOn.subset {k : ℕ} {f : ℕ → ℕ → Fin k} {H₁ H₂ : Finset ℕ}
    (hH₂ : IsFinsetFallowOn f H₂) (hsub : H₁ ⊆ H₂) : IsFinsetFallowOn f H₁ :=
  fun x hx y hy z hz hxy hyz ↦ hH₂ x (hsub hx) y (hsub hy) z (hsub hz) hxy hyz

/-- Every $f$-fallow finite set is $f$-transitive. -/
theorem IsFinsetFallowOn.isFinsetTransitiveOn {k : ℕ} {f : ℕ → ℕ → Fin k} {H : Finset ℕ}
    (hH : IsFinsetFallowOn f H) : IsFinsetTransitiveOn f H :=
  (show IsFallowOn f (H : Set ℕ) from hH).isTransitiveOn

/-- Every pair-homogeneous finite set is $f$-fallow. -/
theorem IsPairHomogeneous.isFinsetFallowOn {k : ℕ} {f : ℕ → ℕ → Fin k} {H : Finset ℕ}
    (hH : IsPairHomogeneous f H) : IsFinsetFallowOn f H := by
  obtain ⟨c, hc⟩ := hH
  intro x hx y hy z hz hxy hyz
  exact Or.inl ((hc x hx z hz (lt_trans hxy hyz)).trans (hc x hx y hy hxy).symm)

/-- Every pair-homogeneous set is $f$-fallow. -/
theorem IsInfPairHomogeneous.isFallowOn {k : ℕ} {f : ℕ → ℕ → Fin k} {H : Set ℕ}
    (hH : IsInfPairHomogeneous f H) : IsFallowOn f H := by
  obtain ⟨c, hc⟩ := hH
  intro x hx y hy z hz hxy hyz
  exact Or.inl ((hc x hx z hz (lt_trans hxy hyz)).trans (hc x hx y hy hxy).symm)

/-- The Fallow Erdős–Moser theorem $\fEM_k$: every `k`-coloring of ordered pairs on `ℕ` admits an
infinite $f$-fallow subset `H : Set ℕ`. -/
theorem fallowEM_infinite (k : ℕ) (f : ℕ → ℕ → Fin k) :
    ∃ H : Set ℕ, H.Infinite ∧ IsFallowOn f H := by
  let g : {e : Finset ℕ // e.card = 2} → Fin k := fun e ↦
    let hne : e.1.Nonempty := Finset.card_pos.mp (by omega)
    f (e.1.min' hne) (e.1.max' hne)
  obtain ⟨H, hHinf, c, hc⟩ := ramsey_infinite 2 k g
  refine ⟨H, hHinf, IsInfPairHomogeneous.isFallowOn ⟨c, fun x hx y hy hxy ↦ ?_⟩⟩
  have hpair : ({x, y} : Finset ℕ).card = 2 := Finset.card_pair hxy.ne
  have hsub : (({x, y} : Finset ℕ) : Set ℕ) ⊆ H := by
    intro a ha
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl <;> assumption
  have hgx := hc ⟨{x, y}, hpair⟩ hsub
  have hne : ({x, y} : Finset ℕ).Nonempty := Finset.card_pos.mp (by omega)
  have hmin : ({x, y} : Finset ℕ).min' hne = x := by
    rw [Finset.min'_eq_iff]
    refine ⟨by simp, fun a ha ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> omega
  have hmax : ({x, y} : Finset ℕ).max' hne = y := by
    rw [Finset.max'_eq_iff]
    refine ⟨by simp, fun a ha ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> omega
  simpa only [g, hmin, hmax] using hgx

private theorem transitiveRT2_infinite_on :
    ∀ (k : ℕ) (S : Set ℕ), S.Infinite → ∀ (f : ℕ → ℕ → Fin k), IsTransitiveOn f S →
      ∃ H : Set ℕ, H ⊆ S ∧ H.Infinite ∧ IsInfPairHomogeneous f H
  | 0, _, _, f, _ => Fin.elim0 (f 0 1)
  | k + 1, S, hS, f, hf => by
    classical
    let c₀ : Fin (k + 1) := Fin.last k
    by_cases hchain :
        ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ n, a n ∈ S) ∧ (∀ n, f (a n) (a (n + 1)) = c₀)
    · obtain ⟨a, ha_mono, ha_mem, ha_col⟩ := hchain
      have hconst : ∀ d i, f (a i) (a (i + 1 + d)) = c₀ := by
        intro d
        induction d with
        | zero => intro i; exact ha_col i
        | succ d ih =>
          intro i
          have h1 := ih i
          have h2 := ha_col (i + 1 + d)
          have htr := hf (a i) (ha_mem i) (a (i + 1 + d)) (ha_mem _)
            (a (i + 1 + d + 1)) (ha_mem _) (ha_mono (by omega)) (ha_mono (by omega))
            (h1.trans h2.symm)
          exact htr.symm.trans h1
      refine ⟨Set.range a, Set.range_subset_iff.mpr ha_mem,
        Set.infinite_range_of_injective ha_mono.injective, c₀, ?_⟩
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      have hlt : i < j := ha_mono.lt_iff_lt.mp hij
      have hjeq : j = i + 1 + (j - i - 1) := by omega
      rw [hjeq]
      exact hconst (j - i - 1) i
    · have hmax : ∀ T : Set ℕ, T ⊆ S → T.Nonempty →
          ∃ m ∈ T, ∀ y ∈ T, m < y → f m y ≠ c₀ := by
        intro T hTS hTne
        by_contra hno
        push Not at hno
        obtain ⟨x₀, hx₀⟩ := hTne
        let step : {x : ℕ // x ∈ T} → {x : ℕ // x ∈ T} := fun x ↦
          let h := hno x.1 x.2
          ⟨Classical.choose h, (Classical.choose_spec h).1⟩
        let a : ℕ → {x : ℕ // x ∈ T} := Nat.rec ⟨x₀, hx₀⟩ (fun _ cur ↦ step cur)
        have ha_lt : ∀ n, (a n).1 < (a (n + 1)).1 := fun n ↦
          (Classical.choose_spec (hno (a n).1 (a n).2)).2.1
        have ha_col : ∀ n, f (a n).1 (a (n + 1)).1 = c₀ := fun n ↦
          (Classical.choose_spec (hno (a n).1 (a n).2)).2.2
        exact hchain ⟨fun n ↦ (a n).1, strictMono_nat_of_lt_succ ha_lt,
          fun n ↦ hTS (a n).2, ha_col⟩
      have htail_ne : ∀ m : ℕ, ({x ∈ S | m < x} : Set ℕ).Nonempty := fun m ↦ by
        obtain ⟨y, hyS, hmy⟩ := hS.exists_gt m
        exact ⟨y, hyS, hmy⟩
      let nextMax : ℕ → ℕ := fun m ↦
        Classical.choose (hmax {x ∈ S | m < x} (fun _ hx ↦ hx.1) (htail_ne m))
      have hnext_mem : ∀ m, nextMax m ∈ S ∧ m < nextMax m := fun m ↦
        (Classical.choose_spec
          (hmax {x ∈ S | m < x} (fun _ hx ↦ hx.1) (htail_ne m))).1
      have hnext_max : ∀ m y, y ∈ S → m < y → nextMax m < y → f (nextMax m) y ≠ c₀ :=
        fun m y hyS hmy hlt ↦
          (Classical.choose_spec
            (hmax {x ∈ S | m < x} (fun _ hx ↦ hx.1) (htail_ne m))).2 y ⟨hyS, hmy⟩ hlt
      let b : ℕ → ℕ := Nat.rec (nextMax 0) (fun _ cur ↦ nextMax cur)
      have hb_mem : ∀ n, b n ∈ S := by
        intro n; cases n with
        | zero => exact (hnext_mem 0).1
        | succ n => exact (hnext_mem (b n)).1
      have hb_lt : ∀ n, b n < b (n + 1) := fun n ↦ (hnext_mem (b n)).2
      have hb_mono : StrictMono b := strictMono_nat_of_lt_succ hb_lt
      have hb_ne : ∀ i j, i < j → f (b i) (b j) ≠ c₀ := by
        intro i j hij
        cases i with
        | zero =>
          exact hnext_max 0 (b j) (hb_mem j) (lt_trans (hnext_mem 0).2 (hb_mono hij)) (hb_mono hij)
        | succ n =>
          exact hnext_max (b n) (b j) (hb_mem j) (hb_mono (by omega)) (hb_mono hij)
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact absurd (Fin.ext (by omega : (f (b 0) (b 1)).1 = c₀.1)) (hb_ne 0 1 (by omega))
      · let S' : Set ℕ := Set.range b
        have hS'sub : S' ⊆ S := Set.range_subset_iff.mpr hb_mem
        have hS'inf : S'.Infinite := Set.infinite_range_of_injective hb_mono.injective
        have hS'lt : ∀ x ∈ S', ∀ y ∈ S', x < y → (f x y).1 < k := by
          rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
          have hne := hb_ne i j (hb_mono.lt_iff_lt.mp hij)
          have hlt := (f (b i) (b j)).2
          have hne_val : (f (b i) (b j)).1 ≠ k := fun h ↦ hne (Fin.ext h)
          omega
        let f' : ℕ → ℕ → Fin k := fun x y ↦
          if h : (f x y).1 < k then ⟨(f x y).1, h⟩ else ⟨0, hk⟩
        have hf'_val : ∀ x ∈ S', ∀ y ∈ S', x < y → (f' x y).1 = (f x y).1 := by
          intro x hx y hy hxy
          have h := hS'lt x hx y hy hxy
          dsimp only [f']
          split_ifs
          rfl
        have hf'_trans : IsTransitiveOn f' S' := by
          intro x hx y hy z hz hxy hyz heq
          have hxy_eq : f x y = f y z := Fin.ext (by
            rw [← hf'_val x hx y hy hxy, ← hf'_val y hy z hz hyz, heq])
          have htr := hf x (hS'sub hx) y (hS'sub hy) z (hS'sub hz) hxy hyz hxy_eq
          exact Fin.ext (by
            rw [hf'_val x hx y hy hxy, hf'_val x hx z hz (lt_trans hxy hyz), htr])
        obtain ⟨H, hHS', hHinf, c', hc'⟩ := transitiveRT2_infinite_on k S' hS'inf f' hf'_trans
        refine ⟨H, hHS'.trans hS'sub, hHinf, c'.castSucc, fun x hx y hy hxy ↦ Fin.ext ?_⟩
        rw [← hf'_val x (hHS' hx) y (hHS' hy) hxy, hc' x hx y hy hxy, Fin.val_castSucc]

/-- Transitive Ramsey's theorem for pairs $\trRT^2_k$: every transitive `k`-coloring of ordered
pairs on `ℕ` admits an infinite homogeneous subset `H : Set ℕ`. -/
theorem transitiveRT2_infinite (k : ℕ) (f : ℕ → ℕ → Fin k) (hf : IsTransitiveOn f Set.univ) :
    ∃ H : Set ℕ, H.Infinite ∧ IsInfPairHomogeneous f H := by
  obtain ⟨H, _, hHinf, hHhom⟩ := transitiveRT2_infinite_on k Set.univ Set.infinite_univ f hf
  exact ⟨H, hHinf, hHhom⟩

/-- The Ascending Descending Sequence principle $\ADS$ ($\trRT^2_2$): every transitive
`2`-coloring of ordered pairs on `ℕ` admits an infinite homogeneous subset `H : Set ℕ`. -/
theorem ads_infinite (f : ℕ → ℕ → Fin 2) (hf : IsTransitiveOn f Set.univ) :
    ∃ H : Set ℕ, H.Infinite ∧ IsInfPairHomogeneous f H :=
  transitiveRT2_infinite 2 f hf

end RamseyCombinatorialDefs

/-! ### 3. Finite Multicolor Ramsey Numbers and Upper Bounds -/

section FiniteRamseyNumbers

/-- The finite diagonal multicolor Ramsey number $R_k(d)$. -/
noncomputable def ramseyNumber (k d : ℕ) : ℕ :=
  SimpleGraph.multicolorCliqueRamsey (fun _ : Fin k ↦ d)

/-- Definitional unfolding of `ramseyNumber`. -/
theorem ramseyNumber_def (k d : ℕ) :
    ramseyNumber k d = SimpleGraph.multicolorCliqueRamsey (fun _ : Fin k ↦ d) := rfl

/-- Over `0` colors, `ramseyNumber 0 d = 2`. -/
@[simp] theorem ramseyNumber_zero_colors (d : ℕ) : ramseyNumber 0 d = 2 :=
  SimpleGraph.multicolorCliqueRamsey_isEmpty _

/-- For `1 ≤ k`, `ramseyNumber k 0 = 0`. -/
@[simp] theorem ramseyNumber_eq_zero_of_d_zero {k : ℕ} (hk : 1 ≤ k) : ramseyNumber k 0 = 0 :=
  SimpleGraph.multicolorCliqueRamsey_eq_zero_of_exists_eq_zero ⟨⟨0, hk⟩, rfl⟩

/-- With `1` color, `ramseyNumber 1 d = d`. -/
@[simp] theorem ramseyNumber_one_color (d : ℕ) : ramseyNumber 1 d = d :=
  SimpleGraph.multicolorCliqueRamsey_unique _

/-- For `1 ≤ k`, `ramseyNumber k 1 = 1`. -/
theorem ramseyNumber_eq_one_of_d_one {k : ℕ} (hk : 1 ≤ k) : ramseyNumber k 1 = 1 :=
  SimpleGraph.multicolorCliqueRamsey_eq_one_of_exists_eq_one (fun _ ↦ le_rfl) ⟨⟨0, hk⟩, rfl⟩

private noncomputable def edgeLabelingOfPairColoring {k N : ℕ} (f : ℕ → ℕ → Fin k) :
    (⊤ : SimpleGraph (Fin N)).EdgeLabeling (Fin k) :=
  fun e ↦ Sym2.lift ⟨fun x y ↦ if x.1 < y.1 then f x.1 y.1 else f y.1 x.1, fun x y ↦ by
    dsimp only
    by_cases hxy : x.1 < y.1
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hxy).elim),
        ite_eq_right_iff.mpr (fun h ↦ (Nat.lt_asymm hxy h).elim)]
    · by_cases hyx : y.1 < x.1
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hxy h).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hyx).elim)]
      · have heq : x.1 = y.1 := Nat.le_antisymm (Nat.not_lt.mp hyx) (Nat.not_lt.mp hxy)
        simp [heq]⟩ e.1

private def pairColoringOfEdgeLabeling {k N : ℕ} (hk : 1 ≤ k)
    (C : (⊤ : SimpleGraph (Fin N)).EdgeLabeling (Fin k)) (x y : ℕ) : Fin k :=
  if h : x < N ∧ y < N ∧ x ≠ y then
    C ⟨s(⟨x, h.1⟩, ⟨y, h.2.1⟩), fun heq ↦ h.2.2 (congrArg Fin.val heq)⟩
  else ⟨0, hk⟩

/-- Threshold characterization of `ramseyNumber k d ≤ N` (`1 ≤ k`) for pair colorings. -/
theorem ramseyNumber_le_iff {k d N : ℕ} (hk : 1 ≤ k) :
    ramseyNumber k d ≤ N ↔
      ∀ f : ℕ → ℕ → Fin k, ∃ H ⊆ Finset.range N, H.card = d ∧ IsPairHomogeneous f H := by
  classical
  rw [ramseyNumber_def, SimpleGraph.multicolorCliqueRamsey_le_iff, SimpleGraph.isEdgeRamsey_iff]
  constructor
  · intro hR f
    obtain ⟨c, ⟨g⟩⟩ := hR (edgeLabelingOfPairColoring f)
    let φ : Fin d → ℕ := fun i ↦ (g i).1
    have hφinj : Function.Injective φ := fun i j hij ↦ g.injective (Fin.val_injective hij)
    refine ⟨Finset.univ.image φ, ?_, ?_, c, ?_⟩
    · intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact Finset.mem_range.mpr (g i).2
    · rw [Finset.card_image_of_injective _ hφinj, Finset.card_fin]
    · intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      have hij : i ≠ j := fun h ↦ by subst h; exact Nat.lt_irrefl _ hxy
      obtain ⟨_, hget⟩ := (SimpleGraph.TopEdgeLabeling.labelGraph_adj (g i) (g j)).mp
        (g.toHom.map_adj hij)
      dsimp only [SimpleGraph.EdgeLabeling.get, edgeLabelingOfPairColoring,
        Sym2.lift_mk] at hget
      rwa [ite_eq_left_iff.mpr (fun h ↦ (h hxy).elim)] at hget
  · intro hH C
    obtain ⟨H, hHsub, hHcard, c, hc⟩ := hH (pairColoringOfEdgeLabeling hk C)
    let emb : Fin d ↪o ℕ := H.orderEmbOfFin hHcard
    have hemb_lt : ∀ i : Fin d, emb i < N := fun i ↦
      Finset.mem_range.mp (hHsub (Finset.orderEmbOfFin_mem H hHcard i))
    let g : Fin d → Fin N := fun i ↦ ⟨emb i, hemb_lt i⟩
    have hginj : Function.Injective g := fun i j hij ↦ emb.injective (congrArg Fin.val hij)
    refine ⟨c, ⟨⟨g, fun {i j} hij ↦ ?_⟩, hginj⟩⟩
    rw [SimpleGraph.TopEdgeLabeling.labelGraph_adj]
    refine ⟨hginj.ne hij, ?_⟩
    dsimp only [SimpleGraph.EdgeLabeling.get]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have h1 := hc (emb i) (Finset.orderEmbOfFin_mem H hHcard i)
        (emb j) (Finset.orderEmbOfFin_mem H hHcard j) (emb.strictMono hlt)
      have hcond : emb i < N ∧ emb j < N ∧ emb i ≠ emb j :=
        ⟨hemb_lt i, hemb_lt j, emb.injective.ne hij⟩
      simpa [pairColoringOfEdgeLabeling, hcond] using h1
    · exact absurd rfl hij
    · have h1 := hc (emb j) (Finset.orderEmbOfFin_mem H hHcard j)
        (emb i) (Finset.orderEmbOfFin_mem H hHcard i) (emb.strictMono hgt)
      have hcond : emb j < N ∧ emb i < N ∧ emb j ≠ emb i :=
        ⟨hemb_lt j, hemb_lt i, emb.injective.ne hij.symm⟩
      have hsymm : (⟨s(g i, g j), hginj.ne hij⟩ : (⊤ : SimpleGraph (Fin N)).edgeSet) =
          ⟨s(g j, g i), hginj.ne hij.symm⟩ := Subtype.ext Sym2.eq_swap
      rw [hsymm]
      simpa [pairColoringOfEdgeLabeling, hcond] using h1

/-- If `ramseyNumber k d ≤ X.card`, every `f : ℕ → ℕ → Fin k` has a `d`-element
pair-homogeneous subset `H ⊆ X`. -/
theorem exists_homogeneous_of_ramseyNumber_le {k d : ℕ} {X : Finset ℕ}
    (hX : ramseyNumber k d ≤ X.card) (f : ℕ → ℕ → Fin k) :
    ∃ H ⊆ X, H.card = d ∧ IsPairHomogeneous f H := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Fin.elim0 (f 0 0)
  · let emb : Fin X.card ↪o ℕ := X.orderEmbOfFin rfl
    let f' : ℕ → ℕ → Fin k := fun a b ↦
      if ha : a < X.card then
        if hb : b < X.card then f (emb ⟨a, ha⟩) (emb ⟨b, hb⟩) else ⟨0, hk⟩
      else ⟨0, hk⟩
    obtain ⟨H₀, hH₀sub, hH₀card, c, hc⟩ := (ramseyNumber_le_iff hk).mp hX f'
    let φ : ℕ → ℕ := fun a ↦ if ha : a < X.card then emb ⟨a, ha⟩ else 0
    have hφ : ∀ {a : ℕ} (ha : a < X.card), φ a = emb ⟨a, ha⟩ := fun ha ↦ by
      dsimp only [φ]; split_ifs; rfl
    have hf' : ∀ {a b : ℕ} (ha : a < X.card) (hb : b < X.card),
        f' a b = f (emb ⟨a, ha⟩) (emb ⟨b, hb⟩) := fun ha hb ↦ by
      dsimp only [f']; split_ifs; rfl
    have hinj : Set.InjOn φ H₀ := by
      intro a ha b hb heq
      have ha' : a < X.card := Finset.mem_range.mp (hH₀sub ha)
      have hb' : b < X.card := Finset.mem_range.mp (hH₀sub hb)
      rw [hφ ha', hφ hb'] at heq
      exact congrArg Fin.val (emb.injective heq)
    refine ⟨H₀.image φ, ?_, ?_, c, ?_⟩
    · intro x hx; rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      have ha' : a < X.card := Finset.mem_range.mp (hH₀sub ha)
      rw [hφ ha']; exact Finset.orderEmbOfFin_mem X rfl ⟨a, ha'⟩
    · rw [Finset.card_image_of_injOn hinj, hH₀card]
    · intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
      have ha' : a < X.card := Finset.mem_range.mp (hH₀sub ha)
      have hb' : b < X.card := Finset.mem_range.mp (hH₀sub hb)
      rw [hφ ha', hφ hb'] at hxy ⊢
      rw [← hf' ha' hb']
      exact hc a ha b hb (emb.lt_iff_lt.mp hxy)

/-- Monotonicity of `ramseyNumber k d` in `k` (`1 ≤ k`) and `d`. -/
theorem ramseyNumber_mono {k k' d d' : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ k') (hd : d ≤ d') :
    ramseyNumber k d ≤ ramseyNumber k' d' := by
  have hk'1 : 1 ≤ k' := le_trans hk1 hk
  rw [ramseyNumber_le_iff hk1]
  intro f
  let inj : Fin k → Fin k' := Fin.castLE hk
  obtain ⟨H', hH'sub, hH'card, c', hc'⟩ :=
    (ramseyNumber_le_iff hk'1).mp (le_refl (ramseyNumber k' d')) (fun x y ↦ inj (f x y))
  obtain ⟨H, hHsub, hHcard⟩ := Finset.exists_subset_card_eq (hH'card ▸ hd)
  refine ⟨H, hHsub.trans hH'sub, hHcard, ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · exact ⟨⟨0, hk1⟩, fun x hx ↦ absurd hx (by simp_all)⟩
  · rcases eq_or_ne d 1 with rfl | hd2
    · refine ⟨⟨0, hk1⟩, fun x hx y hy hxy ↦ ?_⟩
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hHcard; simp_all
    · obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := Finset.one_lt_card.mp (by omega : 1 < H.card)
      rcases lt_or_gt_of_ne hxy₀ with hlt | hgt
      · refine ⟨f x₀ y₀, fun x hx y hy hxy ↦ Fin.castLE_injective hk ?_⟩
        exact (hc' x (hHsub hx) y (hHsub hy) hxy).trans
          (hc' x₀ (hHsub hx₀) y₀ (hHsub hy₀) hlt).symm
      · refine ⟨f y₀ x₀, fun x hx y hy hxy ↦ Fin.castLE_injective hk ?_⟩
        exact (hc' x (hHsub hx) y (hHsub hy) hxy).trans
          (hc' y₀ (hHsub hy₀) x₀ (hHsub hx₀) hgt).symm

/-- Lower bound `d ≤ ramseyNumber k d` for `1 ≤ k`. -/
theorem le_ramseyNumber {k d : ℕ} (hk : 1 ≤ k) : d ≤ ramseyNumber k d := by
  obtain ⟨H, hHsub, hHcard, _⟩ :=
    (ramseyNumber_le_iff hk).mp (le_refl (ramseyNumber k d)) (fun _ _ ↦ ⟨0, hk⟩)
  calc d = H.card := hHcard.symm
    _ ≤ (Finset.range (ramseyNumber k d)).card := Finset.card_le_card hHsub
    _ = ramseyNumber k d := Finset.card_range _

/-- Lower bound `2 ≤ ramseyNumber k d` whenever `2 ≤ d`. -/
theorem two_le_ramseyNumber {k d : ℕ} (hd : 2 ≤ d) : 2 ≤ ramseyNumber k d := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact le_trans hd (le_ramseyNumber hk)

/-- Two-block lower bound `2 * (d - 1) < ramseyNumber k d` for `2 ≤ k` and `3 ≤ d`. -/
theorem two_mul_pred_lt_ramseyNumber {k d : ℕ} (hk : 2 ≤ k) (hd : 3 ≤ d) :
    2 * (d - 1) < ramseyNumber k d := by
  by_contra! hle
  have hk1 : 1 ≤ k := by omega
  let f : ℕ → ℕ → Fin k := fun x y ↦
    if (x < d - 1 ↔ y < d - 1) then ⟨0, hk1⟩ else ⟨1, hk⟩
  obtain ⟨H, hHsub, hHcard, c, hc⟩ := (ramseyNumber_le_iff hk1).mp hle f
  let H₀ := H.filter (fun x ↦ x < d - 1)
  let H₁ := H.filter (fun x ↦ ¬ x < d - 1)
  have hpart : H₀.card + H₁.card = d := by
    rw [Finset.card_filter_add_card_filter_not, hHcard]
  have h0_le : H₀.card ≤ d - 1 := by
    have hsub : H₀ ⊆ Finset.range (d - 1) := fun x hx ↦
      Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
    have hcard := Finset.card_le_card hsub; simp at hcard; omega
  have h1_le : H₁.card ≤ d - 1 := by
    have hsub : H₁ ⊆ Finset.Ico (d - 1) (2 * (d - 1)) := fun x hx ↦
      Finset.mem_Ico.mpr ⟨Nat.not_lt.mp (Finset.mem_filter.mp hx).2,
        Finset.mem_range.mp (hHsub (Finset.mem_filter.mp hx).1)⟩
    have hcard := Finset.card_le_card hsub; simp at hcard; omega
  have hne01 : (⟨1, hk⟩ : Fin k) ≠ ⟨0, hk1⟩ := fun h ↦ by simp at h
  have hno_pair : ∀ S ⊆ H, (∀ x ∈ S, ∀ y ∈ S, (x < d - 1 ↔ y < d - 1)) → S.card ≤ 1 ∨
      c = ⟨0, hk1⟩ := by
    intro S hSH hiff
    by_cases hS1 : S.card ≤ 1
    · exact Or.inl hS1
    · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · have h0 := hc x (hSH hx) y (hSH hy) hlt
        dsimp only [f] at h0; rw [ite_eq_left_iff.mpr (fun h ↦ (h (hiff x hx y hy)).elim)] at h0
        exact Or.inr h0.symm
      · have h0 := hc y (hSH hy) x (hSH hx) hgt
        dsimp only [f] at h0; rw [ite_eq_left_iff.mpr (fun h ↦ (h (hiff y hy x hx)).elim)] at h0
        exact Or.inr h0.symm
  have hc0 : c = ⟨0, hk1⟩ := by
    rcases hno_pair H₀ (Finset.filter_subset _ _)
      (fun x hx y hy ↦ ⟨fun _ ↦ (Finset.mem_filter.mp hy).2, fun _ ↦ (Finset.mem_filter.mp hx).2⟩)
      with h0 | hc0
    · rcases hno_pair H₁ (Finset.filter_subset _ _)
        (fun x hx y hy ↦ ⟨fun h ↦ absurd h (Finset.mem_filter.mp hx).2,
          fun h ↦ absurd h (Finset.mem_filter.mp hy).2⟩) with h1 | hc0
      · omega
      · exact hc0
    · exact hc0
  have hdisj : H₀.card = 0 ∨ H₁.card = 0 := by
    by_contra! hpos
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < H₀.card)
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < H₁.card)
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    rcases lt_or_gt_of_ne (show a ≠ b from fun h ↦ hb'.2 (h ▸ ha'.2)) with hab | hba
    · have h1 := hc a ha'.1 b hb'.1 hab
      rw [hc0] at h1; dsimp only [f] at h1; split_ifs at h1 with hiff'
      · exact hb'.2 (hiff'.mp ha'.2)
      · exact hne01 h1
    · have h1 := hc b hb'.1 a ha'.1 hba
      rw [hc0] at h1; dsimp only [f] at h1; split_ifs at h1 with hiff'
      · exact hb'.2 (hiff'.mpr ha'.2)
      · exact hne01 h1
  omega

/-- Every multinomial coefficient `Nat.multinomial s f` supported in `s` is bounded above by
`s.card ^ (∑ i ∈ s, f i)`. -/
theorem multinomial_le_card_pow {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hs : ∀ i, f i ≠ 0 → i ∈ s) :
    Nat.multinomial s f ≤ s.card ^ (∑ i ∈ s, f i) := by
  classical
  have hsum := Finset.sum_pow_eq_sum_piAntidiag s (fun _ : ι ↦ (1 : ℕ)) (∑ i ∈ s, f i)
  have hcard : (∑ _i ∈ s, (1 : ℕ)) = s.card := by simp
  rw [hcard] at hsum
  have hmem : f ∈ Finset.piAntidiag s (∑ i ∈ s, f i) :=
    Finset.mem_piAntidiag.mpr ⟨rfl, hs⟩
  calc Nat.multinomial s f
      = Nat.multinomial s f * ∏ i ∈ s, (1 : ℕ) ^ f i := by simp
    _ ≤ ∑ k ∈ s.piAntidiag (∑ i ∈ s, f i), Nat.multinomial s k * ∏ i ∈ s, (1 : ℕ) ^ k i :=
        Finset.single_le_sum (f := fun k ↦ Nat.multinomial s k * ∏ i ∈ s, (1 : ℕ) ^ k i)
          (fun g _ ↦ Nat.zero_le _) hmem
    _ = s.card ^ (∑ i ∈ s, f i) := hsum.symm

/-- **Graham–Rothschild–Spencer upper bound**: for every `k ≥ 2` and `d : ℕ`,
`ramseyNumber k d ≤ k ^ (k * d)`. -/
theorem ramseyNumber_le_pow {k d : ℕ} (hk : 2 ≤ k) :
    ramseyNumber k d ≤ k ^ (k * d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [ramseyNumber_eq_zero_of_d_zero (by omega : 1 ≤ k)]
  · have hnt : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
    calc ramseyNumber k d
        ≤ Nat.multinomial Finset.univ (fun _ : Fin k ↦ d - 1) :=
          SimpleGraph.multicolorCliqueRamsey_le_multinomial (fun _ ↦ hd)
      _ ≤ (Finset.univ : Finset (Fin k)).card ^ (∑ _i : Fin k, (d - 1)) :=
          multinomial_le_card_pow _ _ (fun _ _ ↦ Finset.mem_univ _)
      _ = k ^ (k * (d - 1)) := by simp [Finset.sum_const, Finset.card_univ]
      _ ≤ k ^ (k * d) :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left k (Nat.sub_le d 1))

end FiniteRamseyNumbers

end Papers.arxiv_2602_08778

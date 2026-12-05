module

public import PaperLib.SetTheory.Ordinal.KetonenSolovayLargeness
public import Papers.arxiv_2602_08778.CombinatorialDefs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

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
# Ketonen–Solovay Largeness Below $\omega^\omega$, Regular Construction, and Sparsity

Formalization under standard Lean axioms of Section 3 (`prop:largeness-below-omegaomega`),
Subsection 3.1 (`prop:regular-construction`), and Subsection 3.2 (`IsKSSparse`,
`thm:large-dominates-pr`, `lem:omega3-3-sparsity`, and the linear lower-bound claim in
`lem:sparsity-simplified`) of Quentin Le Houérou and Ludovic Patey, *Partition theorems for
Ketonen–Solovay largeness: Hardy-like version* (`arXiv:2602.08778`).

## Main declarations

- `Papers.arxiv_2602_08778.largeness_below_omegaomega` (and its individual parts
  `largeness_below_omegaomega_one`, `largeness_below_omegaomega_two`, and
  `largeness_below_omegaomega_three`): inductive characterizations of
  $\omega^0$-, $\omega^{n+1}$-, and $\omega^n \cdot k$-largeness for finite sets of natural
  numbers (`prop:largeness-below-omegaomega` (1)–(3)).
- `Papers.arxiv_2602_08778.regular_construction`: regular block construction showing that if
  $X_0 < \dots < X_{d-1}$ are $\omega^n$-large and $\{\max X_i : i < d\}$ is $\omega^m$-large,
  then $\bigcup_{i < d} X_i$ is $\omega^{n+m}$-large (`prop:regular-construction`).
- `Papers.arxiv_2602_08778.IsKSSparse`: $\alpha$-sparsity for finite sets $X \subseteq \mathbb{N}$
  ($\forall x < y \in X,\ (x, y]$ is $\alpha$-large), together with monotonicity and growth bounds
  at $\omega$ and $\omega^2$.
- `Papers.arxiv_2602_08778.large_dominates_primrec`: Ketonen–Solovay domination of primitive
  recursive functions by $\omega^n$-largeness (`thm:large-dominates-pr`).
- `Papers.arxiv_2602_08778.omega2_mul_three_sparsity`: $\omega^2 \cdot 3$-sparse sets with
  minimum $\ge 7$ are $(x \mapsto x^{R_x(2x+2)})$-sparse (`lem:omega3-3-sparsity`).
- `Papers.arxiv_2602_08778.max_ge_mul_of_isKSLarge_omega0_opow`: linear lower bound
  $x \cdot m \le \max A$ for $\omega^m$-large sets $A$ with $2 \le x \le \min A$ (Claim in
  `lem:sparsity-simplified`).
-/

@[expose] public section

namespace Papers.arxiv_2602_08778

universe u

/-! ### 1. Ketonen–Solovay Largeness Below $\omega^\omega$ -/

section LargenessBelowOmegaOmega

/-- Every $\omega^n$-large finite set of natural numbers is nonempty. -/
theorem isKSLarge_omega0_opow_nonempty {n : ℕ} {X : Finset ℕ}
    (hX : Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u})) X) :
    X.Nonempty := by
  rcases X.eq_empty_or_nonempty with rfl | hne
  · exact (Finset.not_isKSLarge_empty (Ordinal.opow_pos _ Ordinal.omega0_pos) hX).elim
  · exact hne

/-- The singleton `{0}` is $\omega^{r+1}$-large for every $r \in \mathbb{N}$. -/
theorem isKSLarge_omega0_opow_succ_singleton_zero (r : ℕ) :
    Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ ((r + 1 : ℕ) : Ordinal.{u})) {0} := by
  rw [Nat.cast_succ, Finset.isKSLarge_omega0_opow_succ_iff]
  refine ⟨Finset.singleton_nonempty 0, ?_⟩
  simp

/-- **Ketonen–Solovay inductive characterization below $\omega^\omega$**
(`prop:largeness-below-omegaomega` (1)–(3)):
1. $F$ is $\omega^0$-large iff $F \ne \emptyset$.
2. $F$ is $\omega^{n+1}$-large iff $F$ is nonempty and $F \setminus \{\min F\}$ is
   $(\omega^n \cdot \min F)$-large.
3. $F$ is $(\omega^n \cdot k)$-large iff there exist $k$ strictly ordered $\omega^n$-large
   subsets $B_0 < B_1 < \dots < B_{k-1}$ of $F$. -/
theorem largeness_below_omegaomega (n k : ℕ) (F : Finset ℕ) :
    (Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ (0 : Ordinal.{u})) F ↔ F.Nonempty) ∧
    (Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ ((n : Ordinal.{u}) + 1)) F ↔
      ∃ hF : F.Nonempty,
        Finset.IsKSLarge
          ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) *
            (Nat.cast (F.min' hF) : Ordinal.{u}))
          (F.erase (F.min' hF))) ∧
    (Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) *
        (Nat.cast k : Ordinal.{u})) F ↔
      ∃ B : Fin k → Finset ℕ,
        (∀ i, B i ⊆ F) ∧
        (∀ i j, i < j → Finset.StrictBlockLT (B i) (B j)) ∧
        (∀ i, Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u})) (B i))) :=
  ⟨Finset.isKSLarge_omega0_opow_zero_iff,
   Finset.isKSLarge_omega0_opow_succ_iff,
   Finset.isKSLarge_omega0_opow_mul_iff⟩

/-- Part (1) of `largeness_below_omegaomega`: $F$ is $\omega^0$-large iff $F$ is nonempty. -/
theorem largeness_below_omegaomega_one (F : Finset ℕ) :
    Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ (0 : Ordinal.{u})) F ↔ F.Nonempty :=
  Finset.isKSLarge_omega0_opow_zero_iff

/-- Part (2) of `largeness_below_omegaomega`: $F$ is $\omega^{n+1}$-large iff $F$ is nonempty and
$F \setminus \{\min F\}$ is $(\omega^n \cdot \min F)$-large. -/
theorem largeness_below_omegaomega_two (n : ℕ) (F : Finset ℕ) :
    Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ ((n : Ordinal.{u}) + 1)) F ↔
      ∃ hF : F.Nonempty,
        Finset.IsKSLarge
          ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) *
            (Nat.cast (F.min' hF) : Ordinal.{u}))
          (F.erase (F.min' hF)) :=
  Finset.isKSLarge_omega0_opow_succ_iff

/-- Part (3) of `largeness_below_omegaomega`: $F$ is $(\omega^n \cdot k)$-large iff $F$ contains
$k$ strictly ordered $\omega^n$-large subsets. -/
theorem largeness_below_omegaomega_three (n k : ℕ) (F : Finset ℕ) :
    Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) *
        (Nat.cast k : Ordinal.{u})) F ↔
      ∃ B : Fin k → Finset ℕ,
        (∀ i, B i ⊆ F) ∧
        (∀ i j, i < j → Finset.StrictBlockLT (B i) (B j)) ∧
        (∀ i, Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u})) (B i)) :=
  Finset.isKSLarge_omega0_opow_mul_iff

end LargenessBelowOmegaOmega

/-! ### 2. Regular Construction of $\omega^{n+m}$-Large Sets -/

section RegularConstruction

private lemma strictMono_max'_of_strictBlockLT {d : ℕ} {X : Fin d → Finset ℕ}
    (hXne : ∀ i, (X i).Nonempty)
    (hX_lt : ∀ i j, i < j → Finset.StrictBlockLT (X i) (X j)) :
    StrictMono (fun i : Fin d ↦ (X i).max' (hXne i)) := by
  intro i j hij
  have hlt := (Finset.strictBlockLT_iff_max'_lt_min' (hXne i) (hXne j)).mp (hX_lt i j hij)
  exact hlt.trans_le (Finset.min'_le _ _ (Finset.max'_mem _ (hXne j)))

/-- **Regular construction proposition** (`prop:regular-construction`):
For every $n, m, d \in \mathbb{N}$ and every strictly ordered sequence of $\omega^n$-large sets
$X_0 < \dots < X_{d-1}$ such that $\{\max X_i : i < d\}$ is $\omega^m$-large, the union
$\bigcup_{i < d} X_i$ is $\omega^{n+m}$-large. -/
theorem regular_construction {n m d : ℕ} {X : Fin d → Finset ℕ}
    (hX_lt : ∀ i j, i < j → Finset.StrictBlockLT (X i) (X j))
    (hX_large : ∀ i, Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u})) (X i))
    (hmax_large : Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ (m : Ordinal.{u}))
      (Finset.univ.image fun i ↦
        (X i).max' (isKSLarge_omega0_opow_nonempty (hX_large i)))) :
    Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ ((n + m : ℕ) : Ordinal.{u}))
      (Finset.univ.biUnion X) := by
  induction m generalizing d X with
  | zero =>
    rw [Nat.cast_zero, Finset.isKSLarge_omega0_opow_zero_iff] at hmax_large
    obtain ⟨_, hmem⟩ := hmax_large
    rcases Finset.mem_image.mp hmem with ⟨i₀, _, _⟩
    have hα : (Ordinal.omega0.{u}) ^ ((n + 0 : ℕ) : Ordinal.{u}) < Ordinal.epsilon.{u} 0 :=
      Ordinal.omega0_opow_lt_epsilon0
        ((Ordinal.natCast_lt_omega0 (n + 0)).trans (Ordinal.omega0_lt_epsilon 0))
    have hsub : X i₀ ⊆ Finset.univ.biUnion X :=
      Finset.subset_biUnion_of_mem X (Finset.mem_univ i₀)
    simpa [Nat.add_zero] using (hX_large i₀).mono_subset hα hsub
  | succ m ih =>
    let hXne : ∀ i, (X i).Nonempty := fun i ↦ isKSLarge_omega0_opow_nonempty (hX_large i)
    let φ : Fin d → ℕ := fun i ↦ (X i).max' (hXne i)
    have hφ_mono : StrictMono φ := strictMono_max'_of_strictBlockLT hXne hX_lt
    let Y : Finset ℕ := Finset.univ.image φ
    rw [Nat.cast_succ, Finset.isKSLarge_omega0_opow_succ_iff] at hmax_large
    obtain ⟨hYne, hY'_large⟩ := hmax_large
    set k : ℕ := Y.min' hYne
    obtain ⟨i_any, _⟩ := Finset.image_nonempty.mp hYne
    have hd_pos : 0 < d := i_any.pos
    let i₀ : Fin d := ⟨0, hd_pos⟩
    have hφ0_eq : φ i₀ = k := by
      have hk_mem : k ∈ Y := Finset.min'_mem Y hYne
      rcases Finset.mem_image.mp hk_mem with ⟨i, _, hi⟩
      apply le_antisymm
      · rw [← hi]
        exact hφ_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
      · exact Finset.min'_le Y (φ i₀) (Finset.mem_image_of_mem φ (Finset.mem_univ i₀))
    have hα_succ :
        (Ordinal.omega0.{u}) ^ ((n + (m + 1) : ℕ) : Ordinal.{u}) < Ordinal.epsilon.{u} 0 :=
      Ordinal.omega0_opow_lt_epsilon0
        ((Ordinal.natCast_lt_omega0 (n + (m + 1))).trans (Ordinal.omega0_lt_epsilon 0))
    rcases eq_or_ne k 0 with hk0 | hkne
    · have h0_mem : 0 ∈ Finset.univ.biUnion X := by
        refine Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀, ?_⟩
        have hmax0 : (X i₀).max' (hXne i₀) = 0 := hφ0_eq.trans hk0
        rw [← hmax0]
        exact Finset.max'_mem _ (hXne i₀)
      have h0_sub : ({0} : Finset ℕ) ⊆ Finset.univ.biUnion X :=
        Finset.singleton_subset_iff.mpr h0_mem
      have h0_large :
          Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ ((n + (m + 1) : ℕ) : Ordinal.{u})) {0} := by
        rw [← Nat.add_assoc]
        exact isKSLarge_omega0_opow_succ_singleton_zero (n + m)
      exact h0_large.mono_subset hα_succ h0_sub
    · obtain ⟨B, hB_sub, hB_lt, hB_large⟩ :=
        Finset.isKSLarge_omega0_opow_mul_iff.mp hY'_large
      let S : Fin k → Finset (Fin d) := fun r ↦ Finset.univ.filter fun i : Fin d ↦ φ i ∈ B r
      let emb : ∀ r : Fin k, Fin (S r).card ↪o Fin d := fun r ↦ (S r).orderEmbOfFin rfl
      let Xr : ∀ r : Fin k, Fin (S r).card → Finset ℕ := fun r j ↦ X (emb r j)
      have hXr_lt : ∀ r j₁ j₂, j₁ < j₂ → Finset.StrictBlockLT (Xr r j₁) (Xr r j₂) :=
        fun r j₁ j₂ hj ↦ hX_lt _ _ ((emb r).strictMono hj)
      have hXr_large : ∀ r j,
          Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u})) (Xr r j) :=
        fun r j ↦ hX_large (emb r j)
      have hXr_img : ∀ r : Fin k,
          (Finset.univ.image fun j : Fin (S r).card ↦
            (Xr r j).max' (isKSLarge_omega0_opow_nonempty (hXr_large r j))) = B r := by
        intro r
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, rfl⟩
          have hj_mem : emb r j ∈ S r := Finset.orderEmbOfFin_mem (S r) rfl j
          exact (Finset.mem_filter.mp hj_mem).2
        · intro hy
          have hyY : y ∈ Y := Finset.mem_of_mem_erase (hB_sub r hy)
          rcases Finset.mem_image.mp hyY with ⟨i, _, rfl⟩
          have hi_mem : i ∈ S r := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hy⟩
          have hi_range : i ∈ Set.range (emb r) := by
            rw [Finset.range_orderEmbOfFin]
            exact Finset.mem_coe.mpr hi_mem
          rcases hi_range with ⟨j, hj⟩
          refine ⟨j, ?_⟩
          subst hj
          rfl
      let Z : Fin k → Finset ℕ := fun r ↦ Finset.univ.biUnion (Xr r)
      have hZ_large : ∀ r : Fin k,
          Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ ((n + m : ℕ) : Ordinal.{u})) (Z r) := by
        intro r
        refine ih (hXr_lt r) (hXr_large r) ?_
        rw [hXr_img r]
        exact hB_large r
      have hZ_lt : ∀ r₁ r₂ : Fin k, r₁ < r₂ → Finset.StrictBlockLT (Z r₁) (Z r₂) := by
        intro r₁ r₂ hr x hx y hy
        rcases Finset.mem_biUnion.mp hx with ⟨j₁, _, hx₁⟩
        rcases Finset.mem_biUnion.mp hy with ⟨j₂, _, hy₂⟩
        have h1 : φ (emb r₁ j₁) ∈ B r₁ :=
          (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (S r₁) rfl j₁)).2
        have h2 : φ (emb r₂ j₂) ∈ B r₂ :=
          (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (S r₂) rfl j₂)).2
        have hφ_lt : φ (emb r₁ j₁) < φ (emb r₂ j₂) := hB_lt r₁ r₂ hr _ h1 _ h2
        have hi_lt : emb r₁ j₁ < emb r₂ j₂ := hφ_mono.lt_iff_lt.mp hφ_lt
        exact hX_lt _ _ hi_lt x hx₁ y hy₂
      have hk_lt_Z : ∀ x ∈ Finset.univ.biUnion Z, k < x := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨r, _, hxr⟩
        rcases Finset.mem_biUnion.mp hxr with ⟨j, _, hxj⟩
        have hj_mem : emb r j ∈ S r := Finset.orderEmbOfFin_mem (S r) rfl j
        have hφ_erase : φ (emb r j) ∈ Y.erase k := hB_sub r (Finset.mem_filter.mp hj_mem).2
        rcases Finset.mem_erase.mp hφ_erase with ⟨hne_k, hφ_Y⟩
        have hk_lt_φ : k < φ (emb r j) :=
          lt_of_le_of_ne (Finset.min'_le Y _ hφ_Y) (Ne.symm hne_k)
        have hi₀_lt : i₀ < emb r j := hφ_mono.lt_iff_lt.mp (hφ0_eq.trans_lt hk_lt_φ)
        have hblk : Finset.StrictBlockLT (X i₀) (X (emb r j)) := hX_lt i₀ (emb r j) hi₀_lt
        rw [← hφ0_eq]
        exact hblk (φ i₀) (Finset.max'_mem _ (hXne i₀)) x hxj
      let W : Finset ℕ := insert k (Finset.univ.biUnion Z)
      have hWne : W.Nonempty := ⟨k, Finset.mem_insert_self k _⟩
      have hW_min : W.min' hWne = k := by
        apply le_antisymm
        · exact Finset.min'_le W k (Finset.mem_insert_self k _)
        · refine (Finset.le_min'_iff W hWne).mpr fun x hx ↦ ?_
          rcases Finset.mem_insert.mp hx with rfl | hxZ
          · exact le_rfl
          · exact (hk_lt_Z x hxZ).le
      have hW_erase : W.erase k = Finset.univ.biUnion Z := by
        ext x
        simp only [W, Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hne, rfl | hxZ⟩
          · exact (hne rfl).elim
          · exact hxZ
        · intro hxZ
          exact ⟨(hk_lt_Z x hxZ).ne', Or.inr hxZ⟩
      have hW_large :
          Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ ((n + (m + 1) : ℕ) : Ordinal.{u})) W := by
        rw [← Nat.add_assoc, Nat.cast_succ, Finset.isKSLarge_omega0_opow_succ_iff]
        refine ⟨hWne, ?_⟩
        rw [hW_min, hW_erase]
        exact Finset.isKSLarge_omega0_opow_mul_iff.mpr
          ⟨Z, fun r ↦ Finset.subset_biUnion_of_mem Z (Finset.mem_univ r), hZ_lt, hZ_large⟩
      have hW_sub : W ⊆ Finset.univ.biUnion X := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxZ
        · refine Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀, ?_⟩
          rw [← hφ0_eq]
          exact Finset.max'_mem _ (hXne i₀)
        · rcases Finset.mem_biUnion.mp hxZ with ⟨r, _, hxr⟩
          rcases Finset.mem_biUnion.mp hxr with ⟨j, _, hxj⟩
          exact Finset.mem_biUnion.mpr ⟨emb r j, Finset.mem_univ _, hxj⟩
      exact hW_large.mono_subset hα_succ hW_sub

end RegularConstruction

/-! ### 3. $\alpha$-Sparsity and Primitive Recursive Domination -/

section SparsityAndPrimrec

/-- Ketonen–Solovay $\alpha$-sparsity (`main.tex`, Subsection 3.2): a finite set
$X \subseteq \mathbb{N}$ is $\alpha$-sparse if for every $x, y \in X$ with $x < y$, the half-open
interval $(x, y] \subseteq \mathbb{N}$ is $\alpha$-large. -/
def IsKSSparse (α : Ordinal.{u}) (X : Finset ℕ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x < y → Finset.IsKSLarge α (Finset.Ioc x y)

/-- Definitional unfolding of `IsKSSparse`. -/
theorem isKSSparse_def (α : Ordinal.{u}) (X : Finset ℕ) :
    IsKSSparse α X = ∀ x ∈ X, ∀ y ∈ X, x < y → Finset.IsKSLarge α (Finset.Ioc x y) := rfl

/-- Simplification characterization of `IsKSSparse`. -/
@[simp, grind =]
theorem isKSSparse_iff {α : Ordinal.{u}} {X : Finset ℕ} :
    IsKSSparse α X ↔ ∀ x ∈ X, ∀ y ∈ X, x < y → Finset.IsKSLarge α (Finset.Ioc x y) := Iff.rfl

/-- The empty set is $\alpha$-sparse for every ordinal $\alpha$. -/
theorem isKSSparse_empty (α : Ordinal.{u}) : IsKSSparse α ∅ := by simp

/-- Every singleton set is $\alpha$-sparse for every ordinal $\alpha$. -/
theorem isKSSparse_singleton (α : Ordinal.{u}) (x : ℕ) : IsKSSparse α {x} := by simp

/-- Any subset of an $\alpha$-sparse finite set is $\alpha$-sparse. -/
theorem IsKSSparse.subset {α : Ordinal.{u}} {X Y : Finset ℕ}
    (hY : IsKSSparse α Y) (hXY : X ⊆ Y) : IsKSSparse α X :=
  fun x hx y hy hxy ↦ hY x (hXY hx) y (hXY hy) hxy

/-- Monotonicity of $\omega^n$-sparsity in the exponent $n$: if $m \le n$ and $X$ is
$\omega^n$-sparse, then $X$ is $\omega^m$-sparse. -/
theorem IsKSSparse.mono_omega0_opow {m n : ℕ} (hmn : m ≤ n) {X : Finset ℕ}
    (hX : IsKSSparse ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u})) X) :
    IsKSSparse ((Ordinal.omega0.{u}) ^ (m : Ordinal.{u})) X :=
  fun x hx y hy hxy ↦ Finset.isKSLarge_omega0_opow_mono hmn (hX x hx y hy hxy)

/-- Every $\omega$-sparse finite set is $(x \mapsto 2x)$-sparse (`main.tex`, line 579). -/
theorem IsKSSparse.isFunSparse_of_omega0 {X : Finset ℕ}
    (hX : IsKSSparse (Ordinal.omega0.{u}) X) :
    IsFunSparse (fun x ↦ 2 * x) X := by
  intro x hx y hy hxy
  have h := Finset.le_max'_of_isKSLarge_Ioc_omega0 (hX x hx y hy hxy)
  change 2 * x < y
  omega

/-- Every $\omega^2$-sparse finite set is $(x \mapsto x 2^x)$-sparse (`main.tex`, line 579). -/
theorem IsKSSparse.isFunSparse_of_omega0_sq {X : Finset ℕ}
    (hX : IsKSSparse ((Ordinal.omega0.{u}) ^ (2 : Ordinal.{u})) X) :
    IsFunSparse (fun x ↦ x * 2 ^ x) X :=
  fun x hx y hy hxy ↦ Finset.le_max'_of_isKSLarge_Ioc_omega0_sq (hX x hx y hy hxy)

/-- **Ketonen–Solovay domination of primitive recursive functions** (`thm:large-dominates-pr`):
for every primitive recursive function $g : \mathbb{N} \to \mathbb{N}$,
there exists $n \in \mathbb{N}$ such that every $\omega^n$-large finite set $F$ with
$\min F \ge 1$ satisfies $g(\min F) < \max F$. -/
theorem large_dominates_primrec {g : ℕ → ℕ} (hg : Nat.Primrec g) :
    ∃ n : ℕ, ∀ {F : Finset ℕ} (hF : F.Nonempty),
      1 ≤ F.min' hF →
      Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u})) F →
      g (F.min' hF) < F.max' hF :=
  Finset.exists_omega0_opow_domination_of_primrec hg

/-- Corollary of `large_dominates_primrec`: for every primitive recursive function $g$, there is
$n \in \mathbb{N}$ such that every $\omega^n$-sparse finite set $X$ is $g$-sparse. -/
theorem IsKSSparse.isFunSparse_of_primrec {g : ℕ → ℕ} (hg : Nat.Primrec g) :
    ∃ n : ℕ, ∀ {X : Finset ℕ},
      IsKSSparse ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u})) X →
      IsFunSparse g X := by
  obtain ⟨n, hn⟩ := large_dominates_primrec.{u} (hg.comp Nat.Primrec.pred)
  refine ⟨n, fun {X} hX x hx y hy hxy ↦ ?_⟩
  have hIoc_ne : (Finset.Ioc x y).Nonempty := Finset.nonempty_Ioc.mpr hxy
  have hIoc_min : (Finset.Ioc x y).min' hIoc_ne = x + 1 := by
    apply le_antisymm
    · exact Finset.min'_le _ (x + 1) (Finset.mem_Ioc.mpr ⟨Nat.lt_succ_self x, hxy⟩)
    · exact (Finset.le_min'_iff _ _).mpr fun z hz ↦ (Finset.mem_Ioc.mp hz).1
  have hIoc_max : (Finset.Ioc x y).max' hIoc_ne = y := by
    apply le_antisymm
    · exact (Finset.max'_le_iff _ _).mpr fun z hz ↦ (Finset.mem_Ioc.mp hz).2
    · exact Finset.le_max' _ y (Finset.mem_Ioc.mpr ⟨hxy, le_rfl⟩)
  have hdom := hn hIoc_ne (by omega) (hX x hx y hy hxy)
  rw [hIoc_min, hIoc_max] at hdom
  simpa using hdom

end SparsityAndPrimrec

/-! ### 4. $\omega^2 \cdot 3$-Sparsity and Finite Ramsey Bounds -/

section Omega2MulThreeSparsity

private lemma mul_two_mul_add_two_add_one_le_two_pow {x : ℕ} (hx : 7 ≤ x) :
    x * (2 * x + 2) + 1 ≤ 2 ^ x := by
  induction x, hx using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk2 : 2 * (k * (2 * k + 2) + 1) ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
    rw [pow_succ']
    nlinarith

private lemma pow_pow_le_double_exp {x : ℕ} (hx : 7 ≤ x) :
    x ^ (x ^ (x * (2 * x + 2))) ≤ 2 ^ (2 ^ (x * 2 ^ x)) := by
  have hx_le_pow : x ≤ 2 ^ x := Nat.lt_two_pow_self.le
  have hexp1 : x * x ^ (x * (2 * x + 2)) ≤ 2 ^ (x * 2 ^ x) := by
    calc x * x ^ (x * (2 * x + 2))
        = x ^ (x * (2 * x + 2) + 1) := (pow_succ' x _).symm
      _ ≤ (2 ^ x) ^ (x * (2 * x + 2) + 1) := Nat.pow_le_pow_left hx_le_pow _
      _ ≤ (2 ^ x) ^ (2 ^ x) :=
          Nat.pow_le_pow_right (Nat.two_pow_pos x) (mul_two_mul_add_two_add_one_le_two_pow hx)
      _ = 2 ^ (x * 2 ^ x) := (pow_mul 2 x (2 ^ x)).symm
  calc x ^ (x ^ (x * (2 * x + 2)))
      ≤ (2 ^ x) ^ (x ^ (x * (2 * x + 2))) := Nat.pow_le_pow_left hx_le_pow _
    _ = 2 ^ (x * x ^ (x * (2 * x + 2))) := (pow_mul 2 x _).symm
    _ ≤ 2 ^ (2 ^ (x * 2 ^ x)) := Nat.pow_le_pow_right Nat.zero_lt_two hexp1

private lemma block_omega0_sq_step {B : Finset ℕ}
    (hB : Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ (2 : Ordinal.{u})) B)
    {z : ℕ} (hz1 : 1 ≤ z) (hz_lt : z < B.min' (isKSLarge_omega0_opow_nonempty hB)) :
    z * 2 ^ z < B.max' (isKSLarge_omega0_opow_nonempty hB) := by
  have hBne : B.Nonempty := isKSLarge_omega0_opow_nonempty hB
  set a := B.min' hBne
  set b := B.max' hBne
  have hα : (Ordinal.omega0.{u}) ^ (2 : Ordinal.{u}) < Ordinal.epsilon.{u} 0 :=
    Ordinal.omega0_opow_lt_epsilon0
      ((Ordinal.natCast_lt_omega0 2).trans (Ordinal.omega0_lt_epsilon 0))
  have hsub : B ⊆ Finset.Ioc (a - 1) b := by
    intro u hu
    rw [Finset.mem_Ioc]
    have hau : a ≤ u := Finset.min'_le B u hu
    have hub : u ≤ b := Finset.le_max' B u hu
    exact ⟨by omega, hub⟩
  have hIoc_large : Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ (2 : Ordinal.{u}))
      (Finset.Ioc (a - 1) b) :=
    hB.mono_subset hα hsub
  have ha_step := Finset.le_max'_of_isKSLarge_Ioc_omega0_sq hIoc_large
  have hz_le : z ≤ a - 1 := by omega
  calc z * 2 ^ z ≤ (a - 1) * 2 ^ z := Nat.mul_le_mul_right _ hz_le
    _ ≤ (a - 1) * 2 ^ (a - 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.zero_lt_two hz_le)
    _ < b := ha_step

/-- Every $\omega^2 \cdot 3$-sparse set with minimum $\ge 7$ is $(x \mapsto 2^{2^{x 2^x}})$-sparse
(first part of the proof of `lem:omega3-3-sparsity`, `main.tex`, line 589). -/
theorem isFunSparse_double_exp_of_omega0_sq_mul_three {X : Finset ℕ}
    (hX : IsKSSparse ((Ordinal.omega0.{u}) ^ (2 : Ordinal.{u}) *
      (Nat.cast 3 : Ordinal.{u})) X)
    (hmin : ∀ hXne : X.Nonempty, 7 ≤ X.min' hXne) :
    IsFunSparse (fun x ↦ 2 ^ (2 ^ (x * 2 ^ x))) X := by
  intro x hx y hy hxy
  have hx7 : 7 ≤ x := (hmin ⟨x, hx⟩).trans (Finset.min'_le X x hx)
  obtain ⟨B, hB_sub, hB_lt, hB_large⟩ :=
    Finset.isKSLarge_omega0_opow_mul_iff.mp (hX x hx y hy hxy)
  have hBne : ∀ i : Fin 3, (B i).Nonempty :=
    fun i ↦ isKSLarge_omega0_opow_nonempty (hB_large i)
  have ha0_gt : x < (B 0).min' (hBne 0) :=
    (Finset.mem_Ioc.mp (hB_sub 0 (Finset.min'_mem _ (hBne 0)))).1
  set u₁ : ℕ := x * 2 ^ x
  have hu₁_lt : u₁ < (B 0).max' (hBne 0) :=
    block_omega0_sq_step (hB_large 0) (by omega) ha0_gt
  have hu₁_ge : 2 ^ x ≤ u₁ := by
    calc 2 ^ x = 1 * 2 ^ x := (Nat.one_mul _).symm
      _ ≤ x * 2 ^ x := Nat.mul_le_mul_right _ (by omega)
  have hu₁_pos : 1 ≤ u₁ := (Nat.one_le_two_pow).trans hu₁_ge
  have hb0_lt_a1 : (B 0).max' (hBne 0) < (B 1).min' (hBne 1) :=
    (Finset.strictBlockLT_iff_max'_lt_min' (hBne 0) (hBne 1)).mp (hB_lt 0 1 (by decide))
  set u₂ : ℕ := u₁ * 2 ^ u₁
  have hu₂_lt : u₂ < (B 1).max' (hBne 1) :=
    block_omega0_sq_step (hB_large 1) hu₁_pos (hu₁_lt.trans hb0_lt_a1)
  have hu₂_ge : 2 ^ (x * 2 ^ x) ≤ u₂ := by
    calc 2 ^ (x * 2 ^ x) = 1 * 2 ^ u₁ := (Nat.one_mul _).symm
      _ ≤ u₁ * 2 ^ u₁ := Nat.mul_le_mul_right _ hu₁_pos
  have hu₂_pos : 1 ≤ u₂ := (Nat.one_le_two_pow).trans hu₂_ge
  have hb1_lt_a2 : (B 1).max' (hBne 1) < (B 2).min' (hBne 2) :=
    (Finset.strictBlockLT_iff_max'_lt_min' (hBne 1) (hBne 2)).mp (hB_lt 1 2 (by decide))
  have hu₃_lt : u₂ * 2 ^ u₂ < (B 2).max' (hBne 2) :=
    block_omega0_sq_step (hB_large 2) hu₂_pos (hu₂_lt.trans hb1_lt_a2)
  have hb2_le_y : (B 2).max' (hBne 2) ≤ y :=
    (Finset.mem_Ioc.mp (hB_sub 2 (Finset.max'_mem _ (hBne 2)))).2
  have h2_le_u₂ : 2 ^ (2 ^ (x * 2 ^ x)) ≤ u₂ * 2 ^ u₂ := by
    calc 2 ^ (2 ^ (x * 2 ^ x)) ≤ 2 ^ u₂ := Nat.pow_le_pow_right Nat.zero_lt_two hu₂_ge
      _ = 1 * 2 ^ u₂ := (Nat.one_mul _).symm
      _ ≤ u₂ * 2 ^ u₂ := Nat.mul_le_mul_right _ hu₂_pos
  exact h2_le_u₂.trans_lt (hu₃_lt.trans_le hb2_le_y)

/-- **Ramsey sparsity from $\omega^2 \cdot 3$-sparsity** (`lem:omega3-3-sparsity`):
if $X$ is $\omega^2 \cdot 3$-sparse and $\min X \ge 7$, then $X$ is
$(x \mapsto x^{R_x(2x+2)})$-sparse. -/
theorem omega2_mul_three_sparsity {X : Finset ℕ}
    (hX : IsKSSparse ((Ordinal.omega0.{u}) ^ (2 : Ordinal.{u}) *
      (Nat.cast 3 : Ordinal.{u})) X)
    (hmin : ∀ hXne : X.Nonempty, 7 ≤ X.min' hXne) :
    IsFunSparse (fun x ↦ x ^ ramseyNumber x (2 * x + 2)) X := by
  refine (isFunSparse_double_exp_of_omega0_sq_mul_three hX hmin).mono fun x hx ↦ ?_
  have hx7 : 7 ≤ x := (hmin ⟨x, hx⟩).trans (Finset.min'_le X x hx)
  have hR : ramseyNumber x (2 * x + 2) ≤ x ^ (x * (2 * x + 2)) :=
    ramseyNumber_le_pow (by omega : 2 ≤ x)
  calc x ^ ramseyNumber x (2 * x + 2)
      ≤ x ^ (x ^ (x * (2 * x + 2))) := Nat.pow_le_pow_right (by omega : 1 ≤ x) hR
    _ ≤ 2 ^ (2 ^ (x * 2 ^ x)) := pow_pow_le_double_exp hx7

end Omega2MulThreeSparsity

/-! ### 5. Linear Growth Lower Bound for $\omega^m$-Large Sets -/

section LinearLowerBound

/-- **Linear lower bound for $\omega^m$-large sets** (Claim in `lem:sparsity-simplified`,
`main.tex`, lines 608–614): for $m, x \in \mathbb{N}$ with $x \ge 2$, if $A$ is an $\omega^m$-large
nonempty finite set with $x \le \min A$, then $x \cdot m \le \max A$. -/
theorem max_ge_mul_of_isKSLarge_omega0_opow {m x : ℕ} (hx : 2 ≤ x) {A : Finset ℕ}
    (hA : A.Nonempty) (hmin : x ≤ A.min' hA)
    (hlarge : Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ (m : Ordinal.{u})) A) :
    x * m ≤ A.max' hA := by
  induction m generalizing x A with
  | zero =>
    simp
  | succ m ih =>
    set a₀ : ℕ := A.min' hA
    have ha₀2 : 2 ≤ a₀ := hx.trans hmin
    rw [Nat.cast_succ, Finset.isKSLarge_omega0_opow_succ_iff] at hlarge
    obtain ⟨_, hA'⟩ := hlarge
    obtain ⟨B, hB_sub, hB_lt, hB_large⟩ := Finset.isKSLarge_omega0_opow_mul_iff.mp hA'
    have hBne : ∀ i : Fin a₀, (B i).Nonempty :=
      fun i ↦ isKSLarge_omega0_opow_nonempty (hB_large i)
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have ha₀_pos : 0 < a₀ := by omega
      let i₀ : Fin a₀ := ⟨0, ha₀_pos⟩
      have hmem0 := hB_sub i₀ (Finset.min'_mem _ (hBne i₀))
      rcases Finset.mem_erase.mp hmem0 with ⟨hne0, hmemA0⟩
      have hgt0 : a₀ < (B i₀).min' (hBne i₀) :=
        lt_of_le_of_ne (Finset.min'_le A _ hmemA0) (Ne.symm hne0)
      have hle_max : (B i₀).min' (hBne i₀) ≤ A.max' hA :=
        Finset.le_max' A _ hmemA0
      omega
    · have hiter : ∀ k (hk : k < a₀),
          (a₀ + 1) * m ^ (k + 1) ≤ (B ⟨k, hk⟩).max' (hBne ⟨k, hk⟩) := by
        intro k
        induction k with
        | zero =>
          intro hk
          have hmem0 := hB_sub ⟨0, hk⟩ (Finset.min'_mem _ (hBne ⟨0, hk⟩))
          rcases Finset.mem_erase.mp hmem0 with ⟨hne0, hmemA0⟩
          have hgt0 : a₀ < (B ⟨0, hk⟩).min' (hBne ⟨0, hk⟩) :=
            lt_of_le_of_ne (Finset.min'_le A _ hmemA0) (Ne.symm hne0)
          have hih0 := ih (by omega : 2 ≤ a₀ + 1) (hBne ⟨0, hk⟩) (by omega) (hB_large ⟨0, hk⟩)
          simpa [pow_one] using hih0
        | succ r ihr =>
          intro hk
          have hr : r < a₀ := Nat.lt_of_succ_lt hk
          have hlt_blk : (B ⟨r, hr⟩).max' (hBne ⟨r, hr⟩) <
              (B ⟨r + 1, hk⟩).min' (hBne ⟨r + 1, hk⟩) :=
            (Finset.strictBlockLT_iff_max'_lt_min' (hBne ⟨r, hr⟩) (hBne ⟨r + 1, hk⟩)).mp
              (hB_lt ⟨r, hr⟩ ⟨r + 1, hk⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r)))
          have hprev : 1 ≤ (a₀ + 1) * m ^ (r + 1) :=
            Nat.mul_pos (by omega) (Nat.pow_pos hm_pos)
          have hmin_next : (a₀ + 1) * m ^ (r + 1) + 1 ≤
              (B ⟨r + 1, hk⟩).min' (hBne ⟨r + 1, hk⟩) := by
            have := ihr hr
            omega
          have hih_r := ih (by omega : 2 ≤ (a₀ + 1) * m ^ (r + 1) + 1)
            (hBne ⟨r + 1, hk⟩) hmin_next (hB_large ⟨r + 1, hk⟩)
          calc (a₀ + 1) * m ^ (r + 1 + 1)
              = ((a₀ + 1) * m ^ (r + 1)) * m := by rw [pow_succ]; ring
            _ ≤ ((a₀ + 1) * m ^ (r + 1) + 1) * m := Nat.mul_le_mul_right m (Nat.le_succ _)
            _ ≤ (B ⟨r + 1, hk⟩).max' (hBne ⟨r + 1, hk⟩) := hih_r
      let last : Fin a₀ := ⟨a₀ - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
      have hlast_le : (B last).max' (hBne last) ≤ A.max' hA :=
        Finset.le_max' A _
          (Finset.mem_of_mem_erase (hB_sub last (Finset.max'_mem _ (hBne last))))
      have hlast_bound : (a₀ + 1) * m ^ a₀ ≤ A.max' hA := by
        have h1 := hiter (a₀ - 1) (Nat.sub_lt (by omega) Nat.one_pos)
        have ha₀_sub : a₀ - 1 + 1 = a₀ := Nat.sub_add_cancel (by omega)
        rw [ha₀_sub] at h1
        exact h1.trans hlast_le
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm_pos) with rfl | hm2
      · have hmem0 := hB_sub ⟨0, by omega⟩ (Finset.min'_mem _ (hBne ⟨0, by omega⟩))
        rcases Finset.mem_erase.mp hmem0 with ⟨hne0, hmemA0⟩
        have hgt0 : a₀ < (B ⟨0, by omega⟩).min' (hBne ⟨0, by omega⟩) :=
          lt_of_le_of_ne (Finset.min'_le A _ hmemA0) (Ne.symm hne0)
        have hmax0_le : (B ⟨0, by omega⟩).max' (hBne ⟨0, by omega⟩) ≤ A.max' hA :=
          Finset.le_max' A _
            (Finset.mem_of_mem_erase
              (hB_sub ⟨0, by omega⟩ (Finset.max'_mem _ (hBne ⟨0, by omega⟩))))
        have hB0_omega : Finset.IsKSLarge (Ordinal.omega0.{u}) (B ⟨0, by omega⟩) := by
          simpa [Nat.cast_one, Ordinal.opow_one] using hB_large ⟨0, by omega⟩
        obtain ⟨_, hcard0⟩ := Finset.isKSLarge_omega0_iff.mp hB0_omega
        have hsub0 : B ⟨0, by omega⟩ ⊆ Finset.Icc ((B ⟨0, by omega⟩).min' (hBne ⟨0, by omega⟩))
            ((B ⟨0, by omega⟩).max' (hBne ⟨0, by omega⟩)) := fun z hz ↦
          Finset.mem_Icc.mpr ⟨Finset.min'_le _ z hz, Finset.le_max' _ z hz⟩
        have hcard0_le := Finset.card_le_card hsub0
        rw [Nat.card_Icc] at hcard0_le
        omega
      · have hm2' : 2 ≤ m := hm2
        have hm_sq : 2 * m ≤ m ^ 2 := by rw [sq]; nlinarith
        have hpow_le : m ^ 2 ≤ m ^ a₀ := Nat.pow_le_pow_right hm_pos ha₀2
        calc x * (m + 1)
            ≤ (x + 1) * m ^ 2 := by nlinarith
          _ ≤ (a₀ + 1) * m ^ a₀ :=
              Nat.mul_le_mul (Nat.add_le_add_right hmin 1) hpow_le
          _ ≤ A.max' hA := hlast_bound

end LinearLowerBound

end Papers.arxiv_2602_08778

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patthadon Tantiameorn, Grittin Nuntasombat,
   Jittat Fakcharoenphol, "An Improved Linear Extractable Sketch Data Structure for Flow Count
   Statistics", arXiv:2607.20830, https://arxiv.org/abs/2607.20830, DOI:
   https://doi.org/10.1109/ICSEC67360.2025.11298010. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2607_20830.SolvabilityCounterexamples

import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerRank
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp Repaired Solvability Probability Bounds (Section 4.2)

Proves sharp, rigorous solvability probability lower bounds in the Random-Sets Model
(`main.tex` Section 4.2, where disjoint `L`-element coefficient sets `P_1, ..., P_k ⊆ (ZMod p)ˣ`
are chosen uniformly at random and row `r` entries are chosen uniformly from `P_r`) under
standard Lean axioms:

1. **Transposition double-counting (`card_embedding_filter_le_of_adaptive_unique`)** and
   **equal-column union bound (`card_hasEqualCols_mul_pow_le`)**.
2. **General repaired Lemma (`randomSets_fullRank_prob_ge`)**: For all `k > 1`, `L ≥ 1`, and
   prime `p` with `k * L ≤ p - 1` and `k ^ 2 < p`,
   `Pr[M is full-rank] ≥ 1 - C(k, 2) / L^k - (2^k - 2) / (p - k^2) - Pr[HasAffineColDep M]`.
   In particular, whenever `Pr[HasAffineColDep M] ≤ 2 / (p - k^2)`, this recovers the exact
   paper bound `1 - C(k, 2) / L^k - 2^k / (p - k^2)` (`randomSets_fullRank_prob_ge_paper_bound`).
3. **Unconditional `k = 2` bound (`randomSets_fullRank_prob_ge_k2`)**: Since `HasAffineColDep`
   is empty for `k = 2`, the paper's bound holds unconditionally in the Random-Sets Model.

The assumption-free multilinear without-replacement Schwartz–Zippel theorem, general symbolic
determinant lower bound, and unconditional `k = 3` lower bound are proved in
`Papers.arxiv_2607_20830.SymbolicSolvability`.
-/

public section

namespace Papers.arxiv_2607_20830

/-! ## Combinatorial Transposition Double-Counting for Random Injections -/

/-- Transposition double-counting bound for random injections `α ↪ β`: if `S_R ⊆ S_tot`,
`a₀ φ ∈ S_tot \ S_R` depends only on `φ|_{S_R}`, and `φ (a₀ φ)` is uniquely determined by
`φ|_{S_tot \ {a₀ φ}}` among `Bad` injections, then
`#{φ | Bad φ} * (|β| - (|S_tot| - 1)) ≤ |α ↪ β|`. -/
theorem card_embedding_filter_le_of_adaptive_unique
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (S_R S_tot : Finset α) (hsub : S_R ⊆ S_tot)
    (Bad : (α ↪ β) → Prop) [DecidablePred Bad]
    (a₀ : (α ↪ β) → α)
    (ha_mem : ∀ φ, Bad φ → a₀ φ ∈ S_tot)
    (ha_not : ∀ φ, Bad φ → a₀ φ ∉ S_R)
    (ha_det : ∀ φ₁ φ₂, Bad φ₁ → Bad φ₂ → (∀ x ∈ S_R, φ₁ x = φ₂ x) → a₀ φ₁ = a₀ φ₂)
    (huniq : ∀ φ₁ φ₂, Bad φ₁ → Bad φ₂ →
      (∀ x ∈ S_tot.erase (a₀ φ₁), φ₁ x = φ₂ x) → φ₁ (a₀ φ₁) = φ₂ (a₀ φ₁)) :
    (Finset.univ.filter Bad).card * (Fintype.card β - (S_tot.card - 1)) ≤
      Fintype.card (α ↪ β) := by
  classical
  let B := Finset.univ.filter Bad
  let Pairs := B.sigma fun φ ↦ (Finset.univ : Finset β) \ (S_tot.erase (a₀ φ)).image φ
  have hcard_pairs : Pairs.card = B.card * (Fintype.card β - (S_tot.card - 1)) := by
    rw [Finset.card_sigma]
    have hconst : ∀ φ ∈ B,
        ((Finset.univ : Finset β) \ (S_tot.erase (a₀ φ)).image φ).card =
          Fintype.card β - (S_tot.card - 1) := by
      intro φ hφ
      have hbad : Bad φ := (Finset.mem_filter.mp hφ).2
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Finset.card_image_of_injective _ φ.injective,
        Finset.card_erase_of_mem (ha_mem φ hbad)]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  let f : (Σ _ : α ↪ β, β) → (α ↪ β) :=
    fun p ↦ p.1.trans (Equiv.swap (p.1 (a₀ p.1)) p.2).toEmbedding
  have hinj : Set.InjOn f (Pairs : Set (Σ _ : α ↪ β, β)) := by
    rintro ⟨φ₁, y₁⟩ hp₁ ⟨φ₂, y₂⟩ hp₂ hfeq
    rw [Finset.mem_coe, Finset.mem_sigma] at hp₁ hp₂
    have hbad₁ : Bad φ₁ := (Finset.mem_filter.mp hp₁.1).2
    have hbad₂ : Bad φ₂ := (Finset.mem_filter.mp hp₂.1).2
    have hy₁ : y₁ ∉ (S_tot.erase (a₀ φ₁)).image φ₁ := (Finset.mem_sdiff.mp hp₁.2).2
    have hy₂ : y₂ ∉ (S_tot.erase (a₀ φ₂)).image φ₂ := (Finset.mem_sdiff.mp hp₂.2).2
    have hfix : ∀ (φ : α ↪ β) (y : β), y ∉ (S_tot.erase (a₀ φ)).image φ →
        ∀ x ∈ S_tot.erase (a₀ φ), f ⟨φ, y⟩ x = φ x := by
      intro φ y hy x hx
      have hne_a : φ x ≠ φ (a₀ φ) := fun h ↦ (Finset.mem_erase.mp hx).1 (φ.injective h)
      have hne_y : φ x ≠ y := fun h ↦ hy (Finset.mem_image.mpr ⟨x, hx, h⟩)
      exact Equiv.swap_apply_of_ne_of_ne hne_a hne_y
    have hSR : ∀ x ∈ S_R, φ₁ x = φ₂ x := by
      intro x hx
      have hx₁ : x ∈ S_tot.erase (a₀ φ₁) :=
        Finset.mem_erase.mpr ⟨fun h ↦ ha_not φ₁ hbad₁ (h ▸ hx), hsub hx⟩
      have hx₂ : x ∈ S_tot.erase (a₀ φ₂) :=
        Finset.mem_erase.mpr ⟨fun h ↦ ha_not φ₂ hbad₂ (h ▸ hx), hsub hx⟩
      calc
        φ₁ x = f ⟨φ₁, y₁⟩ x := (hfix φ₁ y₁ hy₁ x hx₁).symm
        _ = f ⟨φ₂, y₂⟩ x := congrArg (fun e : α ↪ β ↦ e x) hfeq
        _ = φ₂ x := hfix φ₂ y₂ hy₂ x hx₂
    have ha_eq : a₀ φ₁ = a₀ φ₂ := ha_det φ₁ φ₂ hbad₁ hbad₂ hSR
    have hS' : ∀ x ∈ S_tot.erase (a₀ φ₁), φ₁ x = φ₂ x := by
      intro x hx₁
      have hx₂ : x ∈ S_tot.erase (a₀ φ₂) := ha_eq ▸ hx₁
      calc
        φ₁ x = f ⟨φ₁, y₁⟩ x := (hfix φ₁ y₁ hy₁ x hx₁).symm
        _ = f ⟨φ₂, y₂⟩ x := congrArg (fun e : α ↪ β ↦ e x) hfeq
        _ = φ₂ x := hfix φ₂ y₂ hy₂ x hx₂
    have hval_eq : φ₁ (a₀ φ₁) = φ₂ (a₀ φ₁) := huniq φ₁ φ₂ hbad₁ hbad₂ hS'
    have hy_eq : y₁ = y₂ := by
      have h1 : f ⟨φ₁, y₁⟩ (a₀ φ₁) = y₁ := Equiv.swap_apply_left _ _
      have h2 : f ⟨φ₂, y₂⟩ (a₀ φ₁) = y₂ := by
        rw [ha_eq]
        exact Equiv.swap_apply_left _ _
      rw [← h1, hfeq, h2]
    have hφ_eq : φ₁ = φ₂ := by
      ext z
      have hz := congrArg (fun e : α ↪ β ↦ e z) hfeq
      change Equiv.swap (φ₁ (a₀ φ₁)) y₁ (φ₁ z) = Equiv.swap (φ₂ (a₀ φ₂)) y₂ (φ₂ z) at hz
      rw [← ha_eq, ← hval_eq, ← hy_eq] at hz
      exact (Equiv.swap (φ₁ (a₀ φ₁)) y₁).injective hz
    subst hφ_eq
    subst hy_eq
    rfl
  calc
    B.card * (Fintype.card β - (S_tot.card - 1)) = Pairs.card := hcard_pairs.symm
    _ = (Pairs.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (α ↪ β)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card (α ↪ β) := Finset.card_univ

/-! ## Equal-Column Union Bound (`main.tex` Section 4.2, line 311) -/

private theorem card_col_eq_mul_pow (k L : ℕ) {t₁ t₂ : Fin k} (hne : t₁ ≠ t₂) :
    (Finset.univ.filter (fun U : Fin k × Fin k → Fin L ↦
      ∀ r : Fin k, U (r, t₁) = U (r, t₂))).card * L ^ k = L ^ (k * k) := by
  let S : Finset (Fin k × Fin k) := Finset.univ.filter fun rc ↦ rc.2 ≠ t₂
  have hcardS : S.card = k * (k - 1) := by
    have hprod : S = (Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ.erase t₂) := by
      ext ⟨r, t⟩
      simp [S]
    rw [hprod, Finset.card_product, Finset.card_univ, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  have hbij :
      (Finset.univ.filter (fun U : Fin k × Fin k → Fin L ↦
        ∀ r : Fin k, U (r, t₁) = U (r, t₂))).card = Fintype.card (S → Fin L) := by
    refine Finset.card_bij (fun U _ x ↦ U x.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro U₁ hU₁ U₂ hU₂ heq
      funext ⟨r, t⟩
      by_cases ht : t = t₂
      · subst ht
        have h1 := (Finset.mem_filter.mp hU₁).2 r
        have h2 := (Finset.mem_filter.mp hU₂).2 r
        have hmem : (r, t₁) ∈ S := by simp [S, hne]
        rw [← h1, ← h2]
        exact congrFun heq ⟨(r, t₁), hmem⟩
      · have hmem : (r, t) ∈ S := by simp [S, ht]
        exact congrFun heq ⟨(r, t), hmem⟩
    · intro g _
      let U : Fin k × Fin k → Fin L := fun rc ↦
        if h : rc.2 = t₂ then g ⟨(rc.1, t₁), by simp [S, hne]⟩
        else g ⟨rc, by simp [S, h]⟩
      refine ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · intro r
        simp [U, hne]
      · funext ⟨⟨r, t⟩, hmem⟩
        have ht : t ≠ t₂ := (Finset.mem_filter.mp hmem).2
        simp [U, ht]
  rw [hbij, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hcardS, ← pow_add]
  have hk : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 t₁)
  have hexp : k * (k - 1) + k = k * k := by
    calc
      k * (k - 1) + k = k * (k - 1 + 1) := by ring
      _ = k * k := by rw [Nat.sub_add_cancel hk]
  rw [hexp]

/-- Union bound on the number of index matrices `U : Fin k × Fin k → Fin L` having two equal
columns: `#{U | HasEqualCols U} * L^k ≤ C(k, 2) * L^(k^2)`. -/
theorem card_hasEqualCols_mul_pow_le (k L : ℕ) [DecidablePred (HasEqualCols (k := k) (L := L))] :
    (Finset.univ.filter (fun U : Fin k × Fin k → Fin L ↦ HasEqualCols U)).card * L ^ k ≤
      Nat.choose k 2 * L ^ (k * k) := by
  let Pairs := Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2)
  have hsub :
      Finset.univ.filter (fun U : Fin k × Fin k → Fin L ↦ HasEqualCols U) ⊆
      Pairs.biUnion fun p ↦ Finset.univ.filter (fun U : Fin k × Fin k → Fin L ↦
        ∀ r : Fin k, U (r, p.1) = U (r, p.2)) := by
    intro U hU
    obtain ⟨t₁, t₂, hne, heq⟩ := (hasEqualCols_iff U).mp (Finset.mem_filter.mp hU).2
    rw [Finset.mem_biUnion]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨(t₁, t₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
    · exact ⟨(t₂, t₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r ↦ (heq r).symm⟩⟩
  have hcard_pairs : Pairs.card = Nat.choose k 2 := by
    have hbij : Pairs.card = ((Finset.univ : Finset (Fin k)).powersetCard 2).card := by
      refine Finset.card_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin k))) ?_ ?_ ?_
      · intro ⟨t₁, t₂⟩ hp
        have hlt : t₁ < t₂ := (Finset.mem_filter.mp hp).2
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, Finset.card_pair hlt.ne⟩
      · intro ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hb heq
        have ha_lt : a₁ < a₂ := (Finset.mem_filter.mp ha).2
        have hb_lt : b₁ < b₂ := (Finset.mem_filter.mp hb).2
        have hmin : ∀ x y : Fin k, x < y → ({x, y} : Finset (Fin k)).min' (by simp) = x := by
          intro x y hxy
          refine le_antisymm (Finset.min'_le _ x (by simp)) (Finset.le_min' _ _ _ ?_)
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact le_rfl
          · exact hxy.le
        have hmax : ∀ x y : Fin k, x < y → ({x, y} : Finset (Fin k)).max' (by simp) = y := by
          intro x y hxy
          refine le_antisymm (Finset.max'_le _ _ _ ?_) (Finset.le_max' _ y (by simp))
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hxy.le
          · exact le_rfl
        have h1 : a₁ = b₁ := by
          rw [← hmin a₁ a₂ ha_lt, ← hmin b₁ b₂ hb_lt]
          congr 1
        have h2 : a₂ = b₂ := by
          rw [← hmax a₁ a₂ ha_lt, ← hmax b₁ b₂ hb_lt]
          congr 1
        exact Prod.ext h1 h2
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        obtain ⟨a, b, hne, rfl⟩ := Finset.card_eq_two.mp hs.2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  calc
    (Finset.univ.filter (fun U : Fin k × Fin k → Fin L ↦ HasEqualCols U)).card * L ^ k
      ≤ (Pairs.biUnion fun p ↦ Finset.univ.filter (fun U : Fin k × Fin k → Fin L ↦
          ∀ r : Fin k, U (r, p.1) = U (r, p.2))).card * L ^ k :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ (∑ p ∈ Pairs, (Finset.univ.filter (fun U : Fin k × Fin k → Fin L ↦
          ∀ r : Fin k, U (r, p.1) = U (r, p.2))).card) * L ^ k :=
        Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ p ∈ Pairs, (Finset.univ.filter (fun U : Fin k × Fin k → Fin L ↦
          ∀ r : Fin k, U (r, p.1) = U (r, p.2))).card * L ^ k := Finset.sum_mul _ _ _
    _ = ∑ _p ∈ Pairs, L ^ (k * k) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        exact card_col_eq_mul_pow k L (Finset.mem_filter.mp hp).2.ne
    _ = Nat.choose k 2 * L ^ (k * k) := by rw [Finset.sum_const, hcard_pairs, smul_eq_mul]

/-! ## Row-Submatrix Elimination Bound (`main.tex` Section 4.2, lines 320–346) -/

/-- Row-submatrix bad event `F_{i, R}` for a fixed column index `i`, row subset `R` of size `i.1`,
and external row `rStar ∉ R`: the `i × i` submatrix on rows `R` and columns `0, ..., i - 1` is
invertible, the unique solution `α` to `M[R, 0..i-1] *ᵥ α = M[R, i]` satisfies `∑ α_j ≠ 1`,
and `α` also satisfies the equation in row `rStar`. -/
private def rowSubmatrixBad {k L p : ℕ} [Fact p.Prime]
    (U : Fin k × Fin k → Fin L) (i : Fin k) (R : Finset (Fin k)) (hR : R.card = i.1)
    (rStar : Fin k) (φ : Fin k × Fin L ↪ (ZMod p)ˣ) : Prop :=
  let M := randomMatrix U φ
  let eR : Fin i.1 ≃ R := (Fintype.equivFinOfCardEq (by simp [hR])).symm
  let subM : Matrix (Fin i.1) (Fin i.1) (ZMod p) :=
    Matrix.of fun a b ↦ M (eR a).1 ⟨b.1, b.2.trans i.2⟩
  let rhs : Fin i.1 → ZMod p := fun a ↦ M (eR a).1 i
  let α : Fin i.1 → ZMod p := subM⁻¹.mulVec rhs
  subM.det ≠ 0 ∧
  (∑ j : Fin i.1, α j) ≠ 1 ∧
  (∑ j : Fin i.1, α j * M rStar ⟨j.1, j.2.trans i.2⟩) = M rStar i

private theorem card_rowSubmatrixBad_le {k L p : ℕ} [Fact p.Prime] (hpk : k ^ 2 < p)
    (U : Fin k × Fin k → Fin L) (i : Fin k) (R : Finset (Fin k)) (hR : R.card = i.1)
    (rStar : Fin k) (hrStar : rStar ∉ R)
    [DecidablePred (rowSubmatrixBad (p := p) U i R hR rStar)] :
    (Finset.univ.filter (rowSubmatrixBad (p := p) U i R hR rStar)).card * (p - k ^ 2) ≤
      Fintype.card (Fin k × Fin L ↪ (ZMod p)ˣ) := by
  let eR : Fin i.1 ≃ R := (Fintype.equivFinOfCardEq (by simp [hR])).symm
  let cols : Finset (Fin k) := Finset.univ.filter fun t : Fin k ↦ t.1 ≤ i.1
  have hcols_card : cols.card = i.1 + 1 := by
    have hbij : cols.card = Fintype.card (Fin (i.1 + 1)) := by
      refine Finset.card_bij (fun t ht ↦ ⟨t.1, Nat.lt_succ_of_le (Finset.mem_filter.mp ht).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro a _ b _ hab
        exact Fin.ext (Fin.mk.inj hab)
      · intro j _
        have hj : j.1 ≤ i.1 := Nat.le_of_lt_succ j.2
        have hjk : j.1 < k := lt_of_le_of_lt hj i.2
        exact ⟨⟨j.1, hjk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
    rw [hbij, Fintype.card_fin]
  let S_R : Finset (Fin k × Fin L) := R.biUnion fun r ↦ cols.image fun t ↦ (r, U (r, t))
  let S_star : Finset (Fin k × Fin L) := cols.image fun t ↦ (rStar, U (rStar, t))
  let S_tot : Finset (Fin k × Fin L) := S_R ∪ S_star
  have hS_star_nonempty : S_star.Nonempty :=
    ⟨(rStar, U (rStar, i)), Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩⟩
  have hS_tot_card : S_tot.card ≤ k ^ 2 := by
    have h1 : S_R.card ≤ R.card * (i.1 + 1) := by
      calc
        S_R.card ≤ ∑ r ∈ R, (cols.image fun t ↦ (r, U (r, t))).card := Finset.card_biUnion_le
        _ ≤ ∑ _r ∈ R, cols.card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
        _ = R.card * (i.1 + 1) := by rw [Finset.sum_const, smul_eq_mul, hcols_card]
    have h2 : S_star.card ≤ i.1 + 1 := by
      calc
        S_star.card ≤ cols.card := Finset.card_image_le
        _ = i.1 + 1 := hcols_card
    have h3 : S_tot.card ≤ S_R.card + S_star.card := Finset.card_union_le _ _
    have hi : i.1 + 1 ≤ k := i.2
    have hsq : (i.1 + 1) * (i.1 + 1) ≤ k * k := Nat.mul_le_mul hi hi
    rw [hR] at h1
    calc
      S_tot.card ≤ i.1 * (i.1 + 1) + (i.1 + 1) := by omega
      _ = (i.1 + 1) * (i.1 + 1) := by ring
      _ ≤ k * k := hsq
      _ = k ^ 2 := (sq k).symm
  let coeffFn (α : Fin i.1 → ZMod p) (u : Fin L) : ZMod p :=
    (∑ j : Fin i.1, if U (rStar, ⟨j.1, j.2.trans i.2⟩) = u then α j else 0) -
      if U (rStar, i) = u then 1 else 0
  have hcoeff_sum : ∀ α : Fin i.1 → ZMod p,
      ∑ u : Fin L, coeffFn α u = (∑ j : Fin i.1, α j) - 1 := by
    intro α
    simp only [coeffFn, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
    · simp
  have hcoeff_zero_outside : ∀ (α : Fin i.1 → ZMod p) (u : Fin L),
      (rStar, u) ∉ S_star → coeffFn α u = 0 := by
    intro α u hu
    have hne : ∀ t ∈ cols, U (rStar, t) ≠ u := fun t ht heq ↦
      hu (Finset.mem_image.mpr ⟨t, ht, by simp [heq]⟩)
    have h1 : ∀ j : Fin i.1, U (rStar, ⟨j.1, j.2.trans i.2⟩) ≠ u := fun j ↦
      hne ⟨j.1, j.2.trans i.2⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2.le⟩)
    have h2 : U (rStar, i) ≠ u :=
      hne i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)
    simp [coeffFn, h1, h2]
  have hpick_ex : ∀ α : Fin i.1 → ZMod p, (∑ j : Fin i.1, α j) ≠ 1 →
      ∃ u : Fin L, (rStar, u) ∈ S_star ∧ coeffFn α u ≠ 0 := by
    intro α hne
    by_contra hall
    push Not at hall
    have hzero : ∑ u : Fin L, coeffFn α u = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases hu : (rStar, u) ∈ S_star
      · exact hall u hu
      · exact hcoeff_zero_outside α u hu
    rw [hcoeff_sum α, sub_eq_zero] at hzero
    exact hne hzero
  let pickU (α : Fin i.1 → ZMod p) : Fin L :=
    if h : (∑ j : Fin i.1, α j) ≠ 1 then Classical.choose (hpick_ex α h)
    else U (rStar, i)
  let getα (φ : Fin k × Fin L ↪ (ZMod p)ˣ) : Fin i.1 → ZMod p :=
    let M := randomMatrix U φ
    let subM : Matrix (Fin i.1) (Fin i.1) (ZMod p) :=
      Matrix.of fun a b ↦ M (eR a).1 ⟨b.1, b.2.trans i.2⟩
    subM⁻¹.mulVec (fun a ↦ M (eR a).1 i)
  have hgetα_eq : ∀ φ₁ φ₂ : Fin k × Fin L ↪ (ZMod p)ˣ,
      (∀ x ∈ S_R, φ₁ x = φ₂ x) → getα φ₁ = getα φ₂ := by
    intro φ₁ φ₂ hSR
    have hsubM :
        (Matrix.of fun a b : Fin i.1 ↦
          randomMatrix U φ₁ (eR a).1 ⟨b.1, b.2.trans i.2⟩) =
        (Matrix.of fun a b : Fin i.1 ↦
          randomMatrix U φ₂ (eR a).1 ⟨b.1, b.2.trans i.2⟩) := by
      ext a b
      simp only [Matrix.of_apply, randomMatrix_apply]
      have hmem : ((eR a).1, U ((eR a).1, ⟨b.1, b.2.trans i.2⟩)) ∈ S_R :=
        Finset.mem_biUnion.mpr ⟨(eR a).1, (eR a).2, Finset.mem_image.mpr
          ⟨⟨b.1, b.2.trans i.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2.le⟩, rfl⟩⟩
      exact congrArg Units.val (hSR _ hmem)
    have hrhs : (fun a : Fin i.1 ↦ randomMatrix U φ₁ (eR a).1 i) =
        (fun a : Fin i.1 ↦ randomMatrix U φ₂ (eR a).1 i) := by
      funext a
      simp only [randomMatrix_apply]
      have hmem : ((eR a).1, U ((eR a).1, i)) ∈ S_R :=
        Finset.mem_biUnion.mpr ⟨(eR a).1, (eR a).2, Finset.mem_image.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩⟩
      exact congrArg Units.val (hSR _ hmem)
    simp only [getα, hsubM, hrhs]
  let a₀ : (Fin k × Fin L ↪ (ZMod p)ˣ) → Fin k × Fin L := fun φ ↦ (rStar, pickU (getα φ))
  have ha_mem : ∀ φ, rowSubmatrixBad U i R hR rStar φ → a₀ φ ∈ S_tot := by
    intro φ hbad
    have hne : (∑ j : Fin i.1, getα φ j) ≠ 1 := hbad.2.1
    have hspec := Classical.choose_spec (hpick_ex (getα φ) hne)
    exact Finset.mem_union_right S_R (by simpa [a₀, pickU, hne] using hspec.1)
  have ha_not : ∀ φ, rowSubmatrixBad U i R hR rStar φ → a₀ φ ∉ S_R := by
    intro φ _ hmem
    obtain ⟨r, hr, hpair⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hpair
    have hr_eq : r = rStar := congrArg Prod.fst heq
    exact hrStar (hr_eq ▸ hr)
  have ha_det : ∀ φ₁ φ₂, rowSubmatrixBad U i R hR rStar φ₁ → rowSubmatrixBad U i R hR rStar φ₂ →
      (∀ x ∈ S_R, φ₁ x = φ₂ x) → a₀ φ₁ = a₀ φ₂ := by
    intro φ₁ φ₂ _ _ hSR
    simp [a₀, hgetα_eq φ₁ φ₂ hSR]
  have huniq : ∀ φ₁ φ₂, rowSubmatrixBad U i R hR rStar φ₁ → rowSubmatrixBad U i R hR rStar φ₂ →
      (∀ x ∈ S_tot.erase (a₀ φ₁), φ₁ x = φ₂ x) → φ₁ (a₀ φ₁) = φ₂ (a₀ φ₁) := by
    intro φ₁ φ₂ hbad₁ hbad₂ hS'
    have hSR : ∀ x ∈ S_R, φ₁ x = φ₂ x := fun x hx ↦
      hS' x (Finset.mem_erase.mpr ⟨fun h ↦ ha_not φ₁ hbad₁ (h ▸ hx), Finset.mem_union_left _ hx⟩)
    have hα_eq : getα φ₁ = getα φ₂ := hgetα_eq φ₁ φ₂ hSR
    let α := getα φ₁
    have hne : (∑ j : Fin i.1, α j) ≠ 1 := hbad₁.2.1
    let u₀ := pickU α
    have hcu₀ : coeffFn α u₀ ≠ 0 := by
      simpa [u₀, pickU, hne] using (Classical.choose_spec (hpick_ex α hne)).2
    have hlin : ∀ φ : Fin k × Fin L ↪ (ZMod p)ˣ,
        (∑ j : Fin i.1, α j * (φ (rStar, U (rStar, ⟨j.1, j.2.trans i.2⟩)) : ZMod p)) -
          (φ (rStar, U (rStar, i)) : ZMod p) =
        ∑ u : Fin L, coeffFn α u * (φ (rStar, u) : ZMod p) := by
      intro φ
      simp only [coeffFn, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp
      · simp
    have heq₁ : ∑ u : Fin L, coeffFn α u * (φ₁ (rStar, u) : ZMod p) = 0 := by
      rw [← hlin φ₁, sub_eq_zero]
      have h1 := hbad₁.2.2
      simpa only [α, getα, randomMatrix_apply] using h1
    have heq₂ : ∑ u : Fin L, coeffFn α u * (φ₂ (rStar, u) : ZMod p) = 0 := by
      rw [← hlin φ₂, sub_eq_zero]
      have h2 := hbad₂.2.2
      have h2' : ∑ j : Fin i.1, getα φ₂ j * (φ₂ (rStar, U (rStar, ⟨j.1, j.2.trans i.2⟩)) : ZMod p) =
          (φ₂ (rStar, U (rStar, i)) : ZMod p) := by
        simpa only [getα, randomMatrix_apply] using h2
      simpa only [α, hα_eq] using h2'
    have hdiff :
        ∑ u : Fin L, coeffFn α u * ((φ₁ (rStar, u) : ZMod p) - (φ₂ (rStar, u) : ZMod p)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, heq₁, heq₂, sub_self]
    have hsing :
        ∑ u : Fin L, coeffFn α u * ((φ₁ (rStar, u) : ZMod p) - (φ₂ (rStar, u) : ZMod p)) =
        coeffFn α u₀ * ((φ₁ (rStar, u₀) : ZMod p) - (φ₂ (rStar, u₀) : ZMod p)) := by
      rw [Finset.sum_eq_single u₀]
      · intro u _ hne_u
        by_cases hmem : (rStar, u) ∈ S_star
        · have hmem' : (rStar, u) ∈ S_tot.erase (a₀ φ₁) :=
            Finset.mem_erase.mpr ⟨by simp [a₀, u₀, α, hne_u], Finset.mem_union_right _ hmem⟩
          rw [hS' _ hmem', sub_self, mul_zero]
        · rw [hcoeff_zero_outside α u hmem, zero_mul]
      · intro hnot; exact (hnot (Finset.mem_univ u₀)).elim
    rw [hsing] at hdiff
    have hval : (φ₁ (rStar, u₀) : ZMod p) = (φ₂ (rStar, u₀) : ZMod p) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hcu₀)
    exact Units.ext hval
  have hmain := card_embedding_filter_le_of_adaptive_unique S_R S_tot (Finset.subset_union_left)
    (rowSubmatrixBad U i R hR rStar) a₀ ha_mem ha_not ha_det huniq
  have hcard_units : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
  have hS_tot_pos : 1 ≤ S_tot.card :=
    Nat.succ_le_of_lt (Finset.card_pos.mpr (hS_star_nonempty.mono Finset.subset_union_right))
  have hsub_le : p - k ^ 2 ≤ Fintype.card (ZMod p)ˣ - (S_tot.card - 1) := by
    rw [hcard_units]
    omega
  exact (Nat.mul_le_mul_left _ hsub_le).trans hmain

/-! ## Main Repaired Lemma (`main.tex` Section 4.2, all `k > 1`) -/

private theorem singular_mem_union_of_not_eqCol_not_affine {k L p : ℕ} [Fact p.Prime] (hk : 1 < k)
    (U : Fin k × Fin k → Fin L) (φ : Fin k × Fin L ↪ (ZMod p)ˣ)
    (hsing : (randomMatrix U φ).rank ≠ k)
    (hnoEq : ¬ HasEqualCols U)
    (hnoAff : ¬ HasAffineColDep (randomMatrix U φ)) :
    ∃ (i : Fin k) (_ : 1 ≤ i.1) (R : Finset (Fin k)) (hR : R.card = i.1),
      let rStar := (Finset.univ \ R).min' (by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : (Finset.univ : Finset (Fin k)) ⊆ R := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card hsub
        rw [Finset.card_univ, Fintype.card_fin, hR] at this
        omega)
      rowSubmatrixBad U i R hR rStar φ := by
  classical
  have : NeZero k := ⟨by omega⟩
  let M := randomMatrix U φ
  let colPrefix (m : ℕ) (hm : m ≤ k) : Fin m → Fin k → ZMod p :=
    fun j r ↦ M r ⟨j.1, lt_of_lt_of_le j.2 hm⟩
  let Dep : Finset (Fin k) :=
    Finset.univ.filter fun i : Fin k ↦ ¬ LinearIndependent (ZMod p) (colPrefix (i.1 + 1) i.2)
  have hDep_nonempty : Dep.Nonempty := by
    refine ⟨⟨k - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro hli
    have hinj : Function.Injective M.mulVec := by
      intro x y hxy
      have h0 : M.mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
      have hcomb : ∑ j : Fin (k - 1 + 1), (x ⟨j.1, by omega⟩ - y ⟨j.1, by omega⟩) •
          colPrefix (k - 1 + 1) (by omega) j = 0 := by
        funext r
        have hr := congrFun h0 r
        simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.zero_apply] at hr
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, colPrefix]
        let e : Fin (k - 1 + 1) ≃ Fin k := finCongr (by omega)
        have hsum :
            ∑ j : Fin (k - 1 + 1), (x (e j) - y (e j)) * M r (e j) =
            ∑ j : Fin k, M r j * (x j - y j) := by
          rw [Equiv.sum_comp e fun j ↦ (x j - y j) * M r j]
          refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        have hcongr :
            (∑ j : Fin (k - 1 + 1), (x ⟨j.1, by omega⟩ - y ⟨j.1, by omega⟩) *
              M r ⟨j.1, lt_of_lt_of_le j.2 (by omega)⟩) =
            ∑ j : Fin (k - 1 + 1), (x (e j) - y (e j)) * M r (e j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hej : (⟨j.1, by omega⟩ : Fin k) = e j := Fin.ext rfl
          rw [hej]
        rw [hcongr, hsum, hr]
      have hall := (Fintype.linearIndependent_iff.mp hli) _ hcomb
      funext j
      have hj_lt : j.1 < k - 1 + 1 := by have := j.2; omega
      have hj := hall ⟨j.1, hj_lt⟩
      exact sub_eq_zero.mp hj
    have hrank : M.rank = k := by
      have h := (FlowSketch.rank_eq_card_iff_mulVec_injective M).mpr hinj
      simpa using h
    exact hsing hrank
  let i₀ : Fin k := Dep.min' hDep_nonempty
  have hi₀_mem : i₀ ∈ Dep := Finset.min'_mem Dep hDep_nonempty
  have hi₀_dep : ¬ LinearIndependent (ZMod p) (colPrefix (i₀.1 + 1) i₀.2) :=
    (Finset.mem_filter.mp hi₀_mem).2
  have hi₀_pos : 1 ≤ i₀.1 := by
    by_contra h0
    have hz : i₀.1 = 0 := by omega
    apply hi₀_dep
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hr0 := congrFun hg 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, colPrefix] at hr0
    have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by have := j.2; omega)
    subst hj0
    have hsum : ∑ t : Fin (i₀.1 + 1), g t * M 0 ⟨t.1, lt_of_lt_of_le t.2 i₀.2⟩ =
        g ⟨0, by omega⟩ * M 0 ⟨0, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · intro t _ hne
        exact (hne (Fin.ext (by have := t.2; omega))).elim
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [hsum] at hr0
    have hM0 : M 0 ⟨0, by omega⟩ ≠ 0 := by
      simp only [M, randomMatrix_apply]
      exact (φ (0, U (0, ⟨0, by omega⟩))).ne_zero
    exact (mul_eq_zero.mp hr0).resolve_right hM0
  have hprev_li : LinearIndependent (ZMod p) (colPrefix i₀.1 i₀.2.le) := by
    let prev : Fin k := ⟨i₀.1 - 1, by omega⟩
    have hnot : prev ∉ Dep := fun hmem ↦ by
      have hle := Finset.min'_le Dep prev hmem
      change i₀.1 ≤ i₀.1 - 1 at hle
      omega
    have hli' : LinearIndependent (ZMod p) (colPrefix (prev.1 + 1) prev.2) := by
      by_contra h
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hlen : prev.1 + 1 = i₀.1 := by simp [prev]; omega
    let e : Fin i₀.1 ≃ Fin (prev.1 + 1) := finCongr hlen.symm
    have hcomp : colPrefix i₀.1 i₀.2.le = colPrefix (prev.1 + 1) prev.2 ∘ e := by
      funext j r
      rfl
    rw [hcomp]
    exact hli'.comp e e.injective
  -- Column i₀ is a linear combination of columns 0, ..., i₀ - 1
  have hcomb_ex : ∃ α : Fin i₀.1 → ZMod p,
      ∀ r : Fin k, (∑ j : Fin i₀.1, α j * M r ⟨j.1, j.2.trans i₀.2⟩) = M r i₀ := by
    rw [Fintype.linearIndependent_iff] at hi₀_dep
    push Not at hi₀_dep
    obtain ⟨g, hg_sum, jbad, hjbad⟩ := hi₀_dep
    have hlast_ne : g ⟨i₀.1, Nat.lt_succ_self _⟩ ≠ 0 := by
      intro hlast
      have h0 : ∑ j : Fin i₀.1, g ⟨j.1, by omega⟩ • colPrefix i₀.1 i₀.2.le j = 0 := by
        rw [← hg_sum, Fin.sum_univ_castSucc]
        have hzero : g (Fin.last i₀.1) • colPrefix (i₀.1 + 1) i₀.2 (Fin.last i₀.1) = 0 := by
          change g ⟨i₀.1, Nat.lt_succ_self _⟩ • _ = 0
          rw [hlast, zero_smul]
        rw [hzero, add_zero]
        rfl
      have hall := Fintype.linearIndependent_iff.mp hprev_li _ h0
      by_cases hlt : jbad.1 < i₀.1
      · exact hjbad (hall ⟨jbad.1, hlt⟩)
      · have hjeq : jbad = ⟨i₀.1, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp; have := jbad.2; omega)
        exact hjbad (hjeq ▸ hlast)
    refine ⟨fun j ↦ -(g ⟨j.1, by omega⟩ / g ⟨i₀.1, Nat.lt_succ_self _⟩), fun r ↦ ?_⟩
    have hr := congrFun hg_sum r
    rw [Fin.sum_univ_castSucc] at hr
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      colPrefix] at hr
    have hr' : (∑ j : Fin i₀.1, g ⟨j.1, by omega⟩ * M r ⟨j.1, j.2.trans i₀.2⟩) +
        g ⟨i₀.1, Nat.lt_succ_self _⟩ * M r i₀ = 0 := hr
    have hmul :
        (∑ j : Fin i₀.1, -(g ⟨j.1, by omega⟩ / g ⟨i₀.1, Nat.lt_succ_self _⟩) *
          M r ⟨j.1, j.2.trans i₀.2⟩) * g ⟨i₀.1, Nat.lt_succ_self _⟩ =
        M r i₀ * g ⟨i₀.1, Nat.lt_succ_self _⟩ := by
      rw [Finset.sum_mul]
      have hrew :
          ∑ j : Fin i₀.1,
            (-(g ⟨j.1, by omega⟩ / g ⟨i₀.1, Nat.lt_succ_self _⟩) *
              M r ⟨j.1, j.2.trans i₀.2⟩) * g ⟨i₀.1, Nat.lt_succ_self _⟩ =
          -(∑ j : Fin i₀.1, g ⟨j.1, by omega⟩ * M r ⟨j.1, j.2.trans i₀.2⟩) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hdiv : g ⟨j.1, by omega⟩ / g ⟨i₀.1, Nat.lt_succ_self _⟩ *
            g ⟨i₀.1, Nat.lt_succ_self _⟩ = g ⟨j.1, by omega⟩ := div_mul_cancel₀ _ hlast_ne
        calc
          (-(g ⟨j.1, by omega⟩ / g ⟨i₀.1, Nat.lt_succ_self _⟩) * M r ⟨j.1, j.2.trans i₀.2⟩) *
              g ⟨i₀.1, Nat.lt_succ_self _⟩
            = -((g ⟨j.1, by omega⟩ / g ⟨i₀.1, Nat.lt_succ_self _⟩ *
                g ⟨i₀.1, Nat.lt_succ_self _⟩) * M r ⟨j.1, j.2.trans i₀.2⟩) := by ring
          _ = -(g ⟨j.1, by omega⟩ * M r ⟨j.1, j.2.trans i₀.2⟩) := by rw [hdiv]
      rw [hrew]
      linear_combination -hr'
    exact mul_right_cancel₀ hlast_ne hmul
  obtain ⟨α, hα⟩ := hcomb_ex
  -- Show ∑ α j ≠ 1 using ¬ HasEqualCols and ¬ HasAffineColDep
  have hsum_ne_one : (∑ j : Fin i₀.1, α j) ≠ 1 := by
    intro hsum1
    have hex1 : ∃ j₁ : Fin i₀.1, α j₁ ≠ 0 := by
      by_contra hall
      push Not at hall
      have : (∑ j : Fin i₀.1, α j) = 0 := Finset.sum_eq_zero fun j _ ↦ hall j
      rw [this] at hsum1
      exact zero_ne_one hsum1
    obtain ⟨j₁, hj₁⟩ := hex1
    by_cases hex2 : ∃ j₂ : Fin i₀.1, j₁ ≠ j₂ ∧ α j₂ ≠ 0
    · obtain ⟨j₂, hne12, hj₂⟩ := hex2
      exact hnoAff ((hasAffineColDep_iff M).mpr
        ⟨i₀, α, hprev_li, hα, ⟨j₁, j₂, hne12, hj₁, hj₂⟩, hsum1⟩)
    · push Not at hex2
      have hα1 : α j₁ = 1 := by
        have hsing : ∑ j : Fin i₀.1, α j = α j₁ := by
          rw [Finset.sum_eq_single j₁]
          · intro j _ hne
            exact hex2 j hne.symm
          · intro hnot; exact (hnot (Finset.mem_univ j₁)).elim
        rw [← hsing, hsum1]
      apply hnoEq
      rw [hasEqualCols_iff]
      refine ⟨⟨j₁.1, j₁.2.trans i₀.2⟩, i₀, fun heq ↦ ?_, fun r ↦ ?_⟩
      · have h1 : j₁.1 = i₀.1 := congrArg Fin.val heq
        have h2 := j₁.2
        omega
      · have hMr : M r ⟨j₁.1, j₁.2.trans i₀.2⟩ = M r i₀ := by
          have h := hα r
          rw [Finset.sum_eq_single j₁] at h
          · simpa [hα1] using h
          · intro j _ hne
            simp [hex2 j hne.symm]
          · intro hnot; exact (hnot (Finset.mem_univ j₁)).elim
        simp only [M, randomMatrix_apply] at hMr
        have hu : φ (r, U (r, ⟨j₁.1, j₁.2.trans i₀.2⟩)) = φ (r, U (r, i₀)) := Units.ext hMr
        exact congrArg Prod.snd (φ.injective hu)
  -- Find an invertible i₀ × i₀ row-submatrix of columns 0, ..., i₀ - 1
  let A : Matrix (Fin k) (Fin i₀.1) (ZMod p) :=
    Matrix.of fun r j ↦ M r ⟨j.1, j.2.trans i₀.2⟩
  have hA_inj : Function.Injective A.mulVec := by
    intro x y hxy
    have h0 : ∑ j : Fin i₀.1, (x j - y j) • colPrefix i₀.1 i₀.2.le j = 0 := by
      funext r
      have hr := congrFun hxy r
      simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply] at hr
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, colPrefix]
      have : ∑ j : Fin i₀.1, (x j - y j) * M r ⟨j.1, j.2.trans i₀.2⟩ =
          (∑ j : Fin i₀.1, M r ⟨j.1, j.2.trans i₀.2⟩ * x j) -
          (∑ j : Fin i₀.1, M r ⟨j.1, j.2.trans i₀.2⟩ * y j) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [this, hr, sub_self]
    funext j
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hprev_li _ h0 j)
  have hA_rank : A.rank = i₀.1 := by
    have h := (FlowSketch.rank_eq_card_iff_mulVec_injective A).mpr hA_inj
    simpa using h
  obtain ⟨rowFn, colFn, hrow_inj, hcol_inj, hsub_det⟩ := Matrix.exists_submatrix_det_ne_zero A
  let rowFn' : Fin i₀.1 → Fin k := fun a ↦ rowFn (finCongr hA_rank.symm a)
  let colFn' : Fin i₀.1 → Fin i₀.1 := fun b ↦ colFn (finCongr hA_rank.symm b)
  have hrow'_inj : Function.Injective rowFn' :=
    hrow_inj.comp (finCongr hA_rank.symm).injective
  have hcol'_inj : Function.Injective colFn' :=
    hcol_inj.comp (finCongr hA_rank.symm).injective
  let R : Finset (Fin k) := Finset.univ.image rowFn'
  have hR : R.card = i₀.1 := by
    rw [Finset.card_image_of_injective _ hrow'_inj, Finset.card_univ, Fintype.card_fin]
  let eR : Fin i₀.1 ≃ R := (Fintype.equivFinOfCardEq (by simp [hR])).symm
  let subM : Matrix (Fin i₀.1) (Fin i₀.1) (ZMod p) :=
    Matrix.of fun a b ↦ M (eR a).1 ⟨b.1, b.2.trans i₀.2⟩
  have hsubM_det : subM.det ≠ 0 := by
    let eRow : Fin i₀.1 ≃ Fin i₀.1 :=
      Equiv.ofBijective
        (fun a ↦ eR.symm ⟨rowFn' a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩)
        ((Finite.injective_iff_bijective).mp fun a₁ a₂ h ↦ by
          have h1 := congrArg (fun x ↦ (eR x).1) h
          simp only [Equiv.apply_symm_apply] at h1
          exact hrow'_inj h1)
    let eCol : Fin i₀.1 ≃ Fin i₀.1 :=
      Equiv.ofBijective colFn' ((Finite.injective_iff_bijective).mp hcol'_inj)
    have hperm :
        (A.submatrix rowFn colFn).submatrix (finCongr hA_rank.symm) (finCongr hA_rank.symm) =
        (subM.submatrix eRow id).submatrix id eCol := by
      ext a b
      simp only [Matrix.submatrix_apply, id_eq, A, subM, Matrix.of_apply, eRow, eCol,
        Equiv.ofBijective_apply, Equiv.apply_symm_apply, rowFn', colFn']
    have hdet1 :
        ((A.submatrix rowFn colFn).submatrix (finCongr hA_rank.symm)
          (finCongr hA_rank.symm)).det ≠ 0 := by
      rw [Matrix.det_submatrix_equiv_self]
      exact hsub_det
    rw [hperm, Matrix.det_permute', Matrix.det_permute] at hdet1
    intro h0
    rw [h0] at hdet1
    simp at hdet1
  have hsubM_mulVec : subM.mulVec α = fun a ↦ M (eR a).1 i₀ := by
    funext a
    simp only [Matrix.mulVec, dotProduct, subM, Matrix.of_apply]
    have h := hα (eR a).1
    rw [← h]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hα_sol : subM⁻¹.mulVec (fun a ↦ M (eR a).1 i₀) = α := by
    rw [← hsubM_mulVec, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul subM (isUnit_iff_ne_zero.mpr hsubM_det), Matrix.one_mulVec]
  refine ⟨i₀, hi₀_pos, R, hR, ?_⟩
  intro rStar
  refine ⟨hsubM_det, ?_, ?_⟩
  · change (∑ j : Fin i₀.1, subM⁻¹.mulVec (fun a ↦ M (eR a).1 i₀) j) ≠ 1
    rw [hα_sol]
    exact hsum_ne_one
  · change (∑ j : Fin i₀.1, subM⁻¹.mulVec (fun a ↦ M (eR a).1 i₀) j *
      M rStar ⟨j.1, j.2.trans i₀.2⟩) = M rStar i₀
    rw [hα_sol]
    exact hα rStar

private theorem sum_choose_Ico_eq (k : ℕ) (hk : 1 < k) :
    ∑ m ∈ Finset.Ico 1 k, Nat.choose k m = 2 ^ k - 2 := by
  have hfull := Nat.sum_range_choose k
  have hsplit :
      ∑ m ∈ Finset.range (k + 1), Nat.choose k m =
      Nat.choose k 0 + (∑ m ∈ Finset.Ico 1 k, Nat.choose k m) + Nat.choose k k := by
    rw [Finset.sum_range_succ, Finset.range_eq_Ico,
      ← Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k)]
  rw [Nat.choose_zero_right, Nat.choose_self] at hsplit
  omega

/-- Sharp repaired Lemma (`main.tex` Section 4.2, lines 306–309):
for every `k > 1`, `L ≥ 1`, and prime `p` with `k * L ≤ p - 1` and `k ^ 2 < p`, under the
Random-Sets Model (`randomSetsPMF k L p`),
`Pr[M is full-rank] ≥ 1 - C(k, 2) / L^k - (2^k - 2) / (p - k^2) - Pr[HasAffineColDep M]`. -/
theorem randomSets_fullRank_prob_ge {k L p : ℕ} [Fact p.Prime]
    (hk : 1 < k) (hL : 1 ≤ L) (hkl : k * L ≤ p - 1) (hpk : k ^ 2 < p) :
    have : Nonempty (RandomSetsSample k L p) := nonempty_randomSetsSample hL hkl
    let μ := randomSetsPMF k L p
    1 - (Nat.choose k 2 : ℝ) / (L : ℝ) ^ k - ((2 ^ k - 2 : ℕ) : ℝ) / ((p : ℝ) - (k : ℝ) ^ 2) -
      (μ.toOuterMeasure {x | HasAffineColDep (randomMatrix x.1 x.2)}).toReal ≤
      (μ.toOuterMeasure {x | (randomMatrix x.1 x.2).rank = k}).toReal := by
  intro hneS μ
  have hcompl :
      (μ.toOuterMeasure {x | (randomMatrix x.1 x.2).rank = k}).toReal +
      (μ.toOuterMeasure {x | (randomMatrix x.1 x.2).rank ≠ k}).toReal = 1 := by
    have := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ
      {x | (randomMatrix x.1 x.2).rank = k}
    simpa [Set.compl_ofPred] using this
  suffices hsing_le :
      (μ.toOuterMeasure {x | (randomMatrix x.1 x.2).rank ≠ k}).toReal ≤
      (Nat.choose k 2 : ℝ) / (L : ℝ) ^ k + ((2 ^ k - 2 : ℕ) : ℝ) / ((p : ℝ) - (k : ℝ) ^ 2) +
      (μ.toOuterMeasure {x | HasAffineColDep (randomMatrix x.1 x.2)}).toReal by
    linarith
  have : DecidablePred (· ∈ {x : RandomSetsSample k L p | (randomMatrix x.1 x.2).rank ≠ k}) :=
    Classical.decPred _
  have : DecidablePred (· ∈ {x : RandomSetsSample k L p |
      HasAffineColDep (randomMatrix x.1 x.2)}) := Classical.decPred _
  rw [show μ = Cslib.Probability.PMF.uniformOfFintype (RandomSetsSample k L p) from
      randomSetsPMF_eq_uniform k L p,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  let N_U : ℕ := Fintype.card (Fin k × Fin k → Fin L)
  let N_φ : ℕ := Fintype.card (Fin k × Fin L ↪ (ZMod p)ˣ)
  have hN_U : N_U = L ^ (k * k) := by
    simp [N_U, Fintype.card_prod, Fintype.card_fin]
  have hN_tot : Fintype.card (RandomSetsSample k L p) = N_U * N_φ := Fintype.card_prod _ _
  have hN_U_pos : (0 : ℝ) < (N_U : ℝ) := by
    rw [hN_U]
    have : 0 < L ^ (k * k) := pow_pos (by omega) _
    exact_mod_cast this
  have hN_φ_pos : (0 : ℝ) < (N_φ : ℝ) := by
    have : Nonempty (Fin k × Fin L ↪ (ZMod p)ˣ) := ⟨hneS.some.2⟩
    exact_mod_cast Fintype.card_pos (α := Fin k × Fin L ↪ (ZMod p)ˣ)
  have hN_tot_pos : (0 : ℝ) < ((N_U * N_φ : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    positivity
  have hLk_pos : (0 : ℝ) < (L : ℝ) ^ k := by positivity
  have hp_sub_pos : (0 : ℝ) < (p : ℝ) - (k : ℝ) ^ 2 := by
    have : (k ^ 2 : ℝ) < (p : ℝ) := by exact_mod_cast hpk
    linarith
  have : DecidablePred (HasEqualCols (k := k) (L := L)) := Classical.decPred _
  have : DecidablePred (fun x : RandomSetsSample k L p ↦
      ¬ HasEqualCols x.1 ∧ ¬ HasAffineColDep (randomMatrix x.1 x.2)) := Classical.decPred _
  let Sing := Finset.univ.filter (fun x : RandomSetsSample k L p ↦
    x ∈ {y | (randomMatrix y.1 y.2).rank ≠ k})
  let EqC := Finset.univ.filter (fun x : RandomSetsSample k L p ↦ HasEqualCols x.1)
  let Aff := Finset.univ.filter (fun x : RandomSetsSample k L p ↦
    x ∈ {y | HasAffineColDep (randomMatrix y.1 y.2)})
  let Rest := Sing.filter fun x ↦ ¬ HasEqualCols x.1 ∧ ¬ HasAffineColDep (randomMatrix x.1 x.2)
  have hcard_split : Sing.card ≤ EqC.card + Aff.card + Rest.card := by
    have hsub : Sing ⊆ (EqC ∪ Aff) ∪ Rest := by
      intro x hx
      by_cases h1 : HasEqualCols x.1
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, h1⟩))
      · by_cases h2 : HasAffineColDep (randomMatrix x.1 x.2)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h1, h2⟩)
    calc
      Sing.card ≤ ((EqC ∪ Aff) ∪ Rest).card := Finset.card_le_card hsub
      _ ≤ (EqC ∪ Aff).card + Rest.card := Finset.card_union_le _ _
      _ ≤ EqC.card + Aff.card + Rest.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  -- Bound 1: EqC.card / (N_U * N_φ) ≤ C(k, 2) / L^k
  have hEqC_le : (EqC.card : ℝ) / ((N_U * N_φ : ℕ) : ℝ) ≤ (Nat.choose k 2 : ℝ) / (L : ℝ) ^ k := by
    have hEqC_eq : EqC.card =
        (Finset.univ.filter (fun U : Fin k × Fin k → Fin L ↦ HasEqualCols U)).card * N_φ := by
      have hprod : EqC = (Finset.univ.filter (fun U : Fin k × Fin k → Fin L ↦ HasEqualCols U)) ×ˢ
          (Finset.univ : Finset (Fin k × Fin L ↪ (ZMod p)ˣ)) := by
        ext ⟨U, φ⟩
        simp [EqC]
      rw [hprod, Finset.card_product, Finset.card_univ]
    have hnat : EqC.card * L ^ k ≤ Nat.choose k 2 * (N_U * N_φ) := by
      rw [hEqC_eq, hN_U]
      calc
        (Finset.univ.filter (fun U : Fin k × Fin k → Fin L ↦ HasEqualCols U)).card * N_φ * L ^ k
          = (Finset.univ.filter (fun U : Fin k × Fin k → Fin L ↦ HasEqualCols U)).card *
              L ^ k * N_φ := by ring
        _ ≤ Nat.choose k 2 * L ^ (k * k) * N_φ :=
            Nat.mul_le_mul_right N_φ (card_hasEqualCols_mul_pow_le k L)
        _ = Nat.choose k 2 * (L ^ (k * k) * N_φ) := by ring
    have hreal : (EqC.card : ℝ) * (L : ℝ) ^ k ≤
        (Nat.choose k 2 : ℝ) * ((N_U * N_φ : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [div_le_div_iff₀ hN_tot_pos hLk_pos]
    exact hreal
  -- Bound 2: Rest.card * (p - k^2) ≤ (2^k - 2) * (N_U * N_φ)
  have hRest_le : (Rest.card : ℝ) / ((N_U * N_φ : ℕ) : ℝ) ≤
      ((2 ^ k - 2 : ℕ) : ℝ) / ((p : ℝ) - (k : ℝ) ^ 2) := by
    have hslice : Rest.card = ∑ U : Fin k × Fin k → Fin L,
        (Finset.univ.filter (fun φ : Fin k × Fin L ↪ (ZMod p)ˣ ↦ (U, φ) ∈ Rest)).card := by
      have heq : Rest = (Finset.univ : Finset (Fin k × Fin k → Fin L)).biUnion fun U ↦
          (Finset.univ.filter (fun φ ↦ (U, φ) ∈ Rest)).image fun φ ↦ (U, φ) := by
        ext ⟨U, φ⟩
        simp
      conv_lhs => rw [heq]
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun U _ ↦ ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
      · intro U₁ _ U₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx₁
        obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hx₂
        exact hne (Prod.mk.inj h2).1.symm
    have hperU : ∀ U : Fin k × Fin k → Fin L,
        (Finset.univ.filter (fun φ : Fin k × Fin L ↪ (ZMod p)ˣ ↦ (U, φ) ∈ Rest)).card *
          (p - k ^ 2) ≤ (2 ^ k - 2) * N_φ := by
      intro U
      let Idx : Finset (Σ m : ℕ, Finset (Fin k)) :=
        (Finset.Ico 1 k).sigma fun m ↦ (Finset.univ : Finset (Fin k)).powersetCard m
      have hIdx_card : Idx.card = 2 ^ k - 2 := by
        rw [Finset.card_sigma]
        have h : ∀ m ∈ Finset.Ico 1 k,
            ((Finset.univ : Finset (Fin k)).powersetCard m).card = Nat.choose k m := by
          intro m _
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        rw [Finset.sum_congr rfl h, sum_choose_Ico_eq k hk]
      let fiber (s : Σ m : ℕ, Finset (Fin k)) : Finset (Fin k × Fin L ↪ (ZMod p)ˣ) :=
        if h : s.1 < k ∧ s.2.card = s.1 then
          let rStar := (Finset.univ \ s.2).min' (by
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            have hsub : (Finset.univ : Finset (Fin k)) ⊆ s.2 :=
              Finset.sdiff_eq_empty_iff_subset.mp hemp
            have := Finset.card_le_card hsub
            rw [Finset.card_univ, Fintype.card_fin, h.2] at this
            omega)
          @Finset.filter _ (rowSubmatrixBad U ⟨s.1, h.1⟩ s.2 h.2 rStar)
            (Classical.decPred _) Finset.univ
        else ∅
      have hcov :
          Finset.univ.filter (fun φ : Fin k × Fin L ↪ (ZMod p)ˣ ↦ (U, φ) ∈ Rest) ⊆
          Idx.biUnion fiber := by
        intro φ hφ
        have hrest := (Finset.mem_filter.mp hφ).2
        have ⟨hsing, hnoEq, hnoAff⟩ := Finset.mem_filter.mp hrest
        have hrank_ne : (randomMatrix U φ).rank ≠ k := (Finset.mem_filter.mp hsing).2
        obtain ⟨i₀, hi₀_pos, R, hR, hbad⟩ :=
          singular_mem_union_of_not_eqCol_not_affine hk U φ hrank_ne hnoEq hnoAff
        rw [Finset.mem_biUnion]
        refine ⟨⟨i₀.1, R⟩, ?_, ?_⟩
        · rw [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_powersetCard]
          exact ⟨⟨hi₀_pos, i₀.2⟩, Finset.subset_univ _, hR⟩
        · simp only [fiber, i₀.2, hR, and_self, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact hbad
      have hfib_le : ∀ s ∈ Idx, (fiber s).card * (p - k ^ 2) ≤ N_φ := by
        intro s _
        simp only [fiber]
        split_ifs with h
        · have hne_s : (Finset.univ \ s.2).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            have hsub : (Finset.univ : Finset (Fin k)) ⊆ s.2 :=
              Finset.sdiff_eq_empty_iff_subset.mp hemp
            have := Finset.card_le_card hsub
            rw [Finset.card_univ, Fintype.card_fin, h.2] at this
            omega
          have hrStar : (Finset.univ \ s.2).min' hne_s ∉ s.2 :=
            (Finset.mem_sdiff.mp (Finset.min'_mem _ hne_s)).2
          exact @card_rowSubmatrixBad_le k L p _ hpk U ⟨s.1, h.1⟩ s.2 h.2
            ((Finset.univ \ s.2).min' hne_s) hrStar (Classical.decPred _)
        · simp
      calc
        (Finset.univ.filter (fun φ ↦ (U, φ) ∈ Rest)).card * (p - k ^ 2)
          ≤ (Idx.biUnion fiber).card * (p - k ^ 2) :=
            Nat.mul_le_mul_right _ (Finset.card_le_card hcov)
        _ ≤ (∑ s ∈ Idx, (fiber s).card) * (p - k ^ 2) :=
            Nat.mul_le_mul_right _ Finset.card_biUnion_le
        _ = ∑ s ∈ Idx, (fiber s).card * (p - k ^ 2) := Finset.sum_mul _ _ _
        _ ≤ ∑ _s ∈ Idx, N_φ := Finset.sum_le_sum hfib_le
        _ = (2 ^ k - 2) * N_φ := by rw [Finset.sum_const, hIdx_card, smul_eq_mul]
    have hnat : Rest.card * (p - k ^ 2) ≤ (2 ^ k - 2) * (N_U * N_φ) := by
      rw [hslice, Finset.sum_mul]
      calc
        ∑ U : Fin k × Fin k → Fin L,
            (Finset.univ.filter (fun φ ↦ (U, φ) ∈ Rest)).card * (p - k ^ 2)
          ≤ ∑ _U : Fin k × Fin k → Fin L, (2 ^ k - 2) * N_φ :=
            Finset.sum_le_sum fun U _ ↦ hperU U
        _ = N_U * ((2 ^ k - 2) * N_φ) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ = (2 ^ k - 2) * (N_U * N_φ) := by ring
    have hreal : (Rest.card : ℝ) * ((p : ℝ) - (k : ℝ) ^ 2) ≤
        ((2 ^ k - 2 : ℕ) : ℝ) * ((N_U * N_φ : ℕ) : ℝ) := by
      have hcast : ((p - k ^ 2 : ℕ) : ℝ) = (p : ℝ) - (k : ℝ) ^ 2 := by
        rw [Nat.cast_sub hpk.le, Nat.cast_pow]
      rw [← hcast]
      exact_mod_cast hnat
    rw [div_le_div_iff₀ hN_tot_pos hp_sub_pos]
    exact hreal
  rw [hN_tot]
  have hsplitR : (Sing.card : ℝ) ≤ (EqC.card : ℝ) + (Aff.card : ℝ) + (Rest.card : ℝ) := by
    exact_mod_cast hcard_split
  calc
    (Sing.card : ℝ) / ((N_U * N_φ : ℕ) : ℝ)
      ≤ ((EqC.card : ℝ) + (Aff.card : ℝ) + (Rest.card : ℝ)) / ((N_U * N_φ : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hsplitR hN_tot_pos.le
    _ = (EqC.card : ℝ) / ((N_U * N_φ : ℕ) : ℝ) +
        (Rest.card : ℝ) / ((N_U * N_φ : ℕ) : ℝ) +
        (Aff.card : ℝ) / ((N_U * N_φ : ℕ) : ℝ) := by ring
    _ ≤ (Nat.choose k 2 : ℝ) / (L : ℝ) ^ k +
        ((2 ^ k - 2 : ℕ) : ℝ) / ((p : ℝ) - (k : ℝ) ^ 2) +
        (Aff.card : ℝ) / ((N_U * N_φ : ℕ) : ℝ) := by linarith

/-- Exact paper-bound corollary (`main.tex` Section 4.2, lines 306–309):
in the Random-Sets Model, whenever `Pr[HasAffineColDep] ≤ 2 / (p - k^2)`,
`Pr[M is full-rank] ≥ 1 - C(k, 2) / L^k - 2^k / (p - k^2)`. -/
theorem randomSets_fullRank_prob_ge_paper_bound {k L p : ℕ} [Fact p.Prime]
    (hk : 1 < k) (hL : 1 ≤ L) (hkl : k * L ≤ p - 1) (hpk : k ^ 2 < p)
    (haff :
      have : Nonempty (RandomSetsSample k L p) := nonempty_randomSetsSample hL hkl
      ((randomSetsPMF k L p).toOuterMeasure
        {x | HasAffineColDep (randomMatrix x.1 x.2)}).toReal ≤
        (2 : ℝ) / ((p : ℝ) - (k : ℝ) ^ 2)) :
    have : Nonempty (RandomSetsSample k L p) := nonempty_randomSetsSample hL hkl
    1 - (Nat.choose k 2 : ℝ) / (L : ℝ) ^ k - (2 : ℝ) ^ k / ((p : ℝ) - (k : ℝ) ^ 2) ≤
      ((randomSetsPMF k L p).toOuterMeasure {x | (randomMatrix x.1 x.2).rank = k}).toReal := by
  intro hne
  have hmain := randomSets_fullRank_prob_ge hk hL hkl hpk
  dsimp only at hmain haff
  have h2k : 2 ≤ 2 ^ k := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have hcast : ((2 ^ k - 2 : ℕ) : ℝ) = (2 : ℝ) ^ k - 2 := by
    rw [Nat.cast_sub h2k, Nat.cast_pow]
    norm_num
  have hsub : ((2 ^ k - 2 : ℕ) : ℝ) / ((p : ℝ) - (k : ℝ) ^ 2) +
      (2 : ℝ) / ((p : ℝ) - (k : ℝ) ^ 2) = (2 : ℝ) ^ k / ((p : ℝ) - (k : ℝ) ^ 2) := by
    rw [← add_div, hcast, sub_add_cancel]
  linarith

/-- Unconditional `k = 2` solvability bound in the Random-Sets Model (zero extra assumptions):
for all `L ≥ 1` and prime `p` with `2 * L ≤ p - 1` and `4 < p`,
`Pr[M is full-rank] ≥ 1 - 1 / L^2 - 2 / (p - 4) ≥ 1 - C(2, 2) / L^2 - 2^2 / (p - 2^2)`. -/
theorem randomSets_fullRank_prob_ge_k2 {L p : ℕ} [Fact p.Prime]
    (hL : 1 ≤ L) (h2L : 2 * L ≤ p - 1) (hp4 : 4 < p) :
    have : Nonempty (RandomSetsSample 2 L p) := nonempty_randomSetsSample hL h2L
    let μ := randomSetsPMF 2 L p
    1 - (1 : ℝ) / (L : ℝ) ^ 2 - (2 : ℝ) / ((p : ℝ) - 4) ≤
      (μ.toOuterMeasure {x | (randomMatrix x.1 x.2).rank = 2}).toReal ∧
    1 - (Nat.choose 2 2 : ℝ) / (L : ℝ) ^ 2 - (2 : ℝ) ^ 2 / ((p : ℝ) - (2 : ℝ) ^ 2) ≤
      (μ.toOuterMeasure {x | (randomMatrix x.1 x.2).rank = 2}).toReal := by
  intro hne μ
  have hmain := randomSets_fullRank_prob_ge (k := 2) (L := L) (p := p)
    (by omega) hL h2L (by omega)
  dsimp only at hmain
  have haff0 : (μ.toOuterMeasure {x | HasAffineColDep (randomMatrix x.1 x.2)}).toReal = 0 := by
    have hemp : {x : RandomSetsSample 2 L p | HasAffineColDep (randomMatrix x.1 x.2)} = ∅ := by
      ext x
      simp [not_hasAffineColDep_two]
    simp [hemp]
  have hch : (Nat.choose 2 2 : ℝ) = 1 := by norm_num [Nat.choose]
  have hpow2 : ((2 ^ 2 - 2 : ℕ) : ℝ) = 2 := by norm_num
  have hpow4 : ((2 : ℝ) ^ 2) = 4 := by norm_num
  have h1 : 1 - (1 : ℝ) / (L : ℝ) ^ 2 - (2 : ℝ) / ((p : ℝ) - 4) ≤
      (μ.toOuterMeasure {x | (randomMatrix x.1 x.2).rank = 2}).toReal := by
    change 1 - (Nat.choose 2 2 : ℝ) / (L : ℝ) ^ 2 -
        ((2 ^ 2 - 2 : ℕ) : ℝ) / ((p : ℝ) - (2 : ℝ) ^ 2) -
        (μ.toOuterMeasure {x | HasAffineColDep (randomMatrix x.1 x.2)}).toReal ≤
      (μ.toOuterMeasure {x | (randomMatrix x.1 x.2).rank = 2}).toReal at hmain
    rw [haff0, hch, hpow2, hpow4] at hmain
    linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) - 4 := by
    have : (4 : ℝ) < (p : ℝ) := by exact_mod_cast hp4
    linarith
  have h2 : (2 : ℝ) / ((p : ℝ) - 4) ≤ (4 : ℝ) / ((p : ℝ) - 4) :=
    div_le_div_of_nonneg_right (by norm_num) hp_pos.le
  refine ⟨h1, ?_⟩
  rw [hch, hpow4]
  linarith

end Papers.arxiv_2607_20830

end

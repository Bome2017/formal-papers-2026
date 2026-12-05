module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. García-Marco, R. Tapia-Ramos, A.
   Vigneron-Tenorio, "A note on strong affine semigroups", arXiv:2606.28420,
   https://arxiv.org/abs/2606.28420. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28420.IndispensableBetti

import Mathlib.Tactic.FinCases

/-!
# Example at Lines 653–660: Semigroup $S_{28}$ and Betti Degrees

Formalizes the Cohen–Macaulay simplicial special strong affine semigroup
$S_{28} = \langle E_{28} \cup A_{28} \rangle$ with $E_{28} = \{(1, 2), (2, 0)\}$ and
$A_{28} = \{(4, 3), (5, 4), (6, 5)\}$ (`Strong_arXiv.tex`, lines 653–660):

- `mem_S28_iff`, `mem_S28_iff_convexBody`: normal-form and convex-body characterizations.
- `multSet_extraGensSet_S28`: `multSet S28 = E28` and `extraGensSet S28 = A28`.
- `example28_properties`: `S28` is simplicial (`IsSimplicialStrongWithCardMult`), special strong
  (`IsSpecialStrong`), and Cohen–Macaulay (`TauCeti.Ring.IsCohenMacaulay (AddMonoidAlgebra k S28)`).
- `example28_bettiDegrees`: the Betti degree set of $I_{S_{28}}$ is
  $\{(8, 6), (9, 7), (10, 8), (11, 9), (12, 10)\}$.

## Source correspondence

- `Strong_arXiv.tex`, Section 7, Example (lines 653–660).

## Formalization Notes

None for this example.
-/

public section

namespace Papers.arxiv_2606_28420

open Algebra Function PointedCone

private def e28Pairs : List (ℕ × ℕ) := [(1, 2), (2, 0)]

private def a28Pairs : List (ℕ × ℕ) := [(4, 3), (5, 4), (6, 5)]

/-- The multiplicity set $E_{28} = \{(1, 2), (2, 0)\}$ (Example at lines 653–660). -/
def E28 : Set (Fin 2 → ℕ) := {x | (x 0, x 1) ∈ e28Pairs}

theorem mem_E28_iff (x : Fin 2 → ℕ) : x ∈ E28 ↔ (x 0, x 1) ∈ [(1, 2), (2, 0)] := by
  rw [E28, e28Pairs]; rfl

/-- The non-multiplicity generator set $A_{28} = \{(4, 3), (5, 4), (6, 5)\}$. -/
def A28 : Set (Fin 2 → ℕ) := {x | (x 0, x 1) ∈ a28Pairs}

theorem mem_A28_iff (x : Fin 2 → ℕ) :
    x ∈ A28 ↔ (x 0, x 1) ∈ [(4, 3), (5, 4), (6, 5)] := by
  rw [A28, a28Pairs]; rfl

/-- The affine semigroup $S_{28} = \langle E_{28} \cup A_{28} \rangle$. -/
def S28 : AddSubmonoid (Fin 2 → ℕ) := AddSubmonoid.closure (E28 ∪ A28)

theorem S28_def : S28 = AddSubmonoid.closure (E28 ∪ A28) := by rw [S28]

private lemma mem_S28_of_e {a b : ℕ} (h : (a, b) ∈ e28Pairs) : ![a, b] ∈ S28 := by
  rw [S28_def]
  exact AddSubmonoid.subset_closure (Or.inl ((mem_E28_iff _).mpr (by simpa [e28Pairs] using h)))

private lemma mem_S28_of_a {a b : ℕ} (h : (a, b) ∈ a28Pairs) : ![a, b] ∈ S28 := by
  rw [S28_def]
  exact AddSubmonoid.subset_closure (Or.inr ((mem_A28_iff _).mpr (by simpa [a28Pairs] using h)))

/-- `S28` is finitely generated. -/
theorem fg_S28 : S28.FG := by
  let L : Finset (Fin 2 → ℕ) := {![1, 2], ![2, 0], ![4, 3], ![5, 4], ![6, 5]}
  have hcoe : (L : Set (Fin 2 → ℕ)) = E28 ∪ A28 := by
    ext x
    simp only [L, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_union, mem_E28_iff, mem_A28_iff,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp
    · rintro (hE | hA)
      · rcases hE with h | h <;> [left; (right; left)] <;>
          (ext i; fin_cases i <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h])
      · rcases hA with h | h | h
        · right; right; left
          ext i; fin_cases i <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h]
        · right; right; right; left
          ext i; fin_cases i <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h]
        · right; right; right; right
          ext i; fin_cases i <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h]
  exact AddSubmonoid.isAddFG_iff.mpr ⟨L, hcoe ▸ S28_def.symm⟩

/-- Exact mod-4 / normal-form characterization of `S28`: `x ∈ S28` iff `x ∈ <(1,2),(2,0)> + W`
with `W = {(0,0), (4,3), (5,4), (6,5)}` (explicitly, in terms of `2 * x 0 - x 1`). -/
theorem mem_S28_iff (x : Fin 2 → ℕ) :
    x ∈ S28 ↔
      (x 1 ≤ 2 * x 0 ∧ ((2 * x 0 - x 1) % 4 = 0)) ∨
      (3 ≤ x 1 ∧ 5 + x 1 ≤ 2 * x 0 ∧ ((2 * x 0 - x 1) % 4 = 1)) ∨
      (4 ≤ x 1 ∧ 6 + x 1 ≤ 2 * x 0 ∧ ((2 * x 0 - x 1) % 4 = 2)) ∨
      (5 ≤ x 1 ∧ 7 + x 1 ≤ 2 * x 0 ∧ ((2 * x 0 - x 1) % 4 = 3)) := by
  have mod4_cases (s : Fin 2 → ℕ) :
      ((s 1 ≤ 2 * s 0 ∧ ((2 * s 0 - s 1) % 4 = 0)) ∨
      (3 ≤ s 1 ∧ 5 + s 1 ≤ 2 * s 0 ∧ ((2 * s 0 - s 1) % 4 = 1)) ∨
      (4 ≤ s 1 ∧ 6 + s 1 ≤ 2 * s 0 ∧ ((2 * s 0 - s 1) % 4 = 2)) ∨
      (5 ≤ s 1 ∧ 7 + s 1 ≤ 2 * s 0 ∧ ((2 * s 0 - s 1) % 4 = 3))) →
      (∃ a b : ℕ, a • ![1, 2] + b • ![2, 0] = s) ∨
      (∃ a b : ℕ, a • ![1, 2] + b • ![2, 0] + ![4, 3] = s) ∨
      (∃ a b : ℕ, a • ![1, 2] + b • ![2, 0] + ![5, 4] = s) ∨
      (∃ a b : ℕ, a • ![1, 2] + b • ![2, 0] + ![6, 5] = s) := by
    rintro (⟨h1, hmod⟩ | ⟨h1, h2, hmod⟩ | ⟨h1, h2, hmod⟩ | ⟨h1, h2, hmod⟩)
    · left; refine ⟨s 1 / 2, (2 * s 0 - s 1) / 4, ?_⟩
      ext i; fin_cases i <;> simp <;> omega
    · right; left; refine ⟨(s 1 - 3) / 2, (2 * s 0 - s 1 - 5) / 4, ?_⟩
      ext i; fin_cases i <;> simp <;> omega
    · right; right; left; refine ⟨(s 1 - 4) / 2, (2 * s 0 - s 1 - 6) / 4, ?_⟩
      ext i; fin_cases i <;> simp <;> omega
    · right; right; right; refine ⟨(s 1 - 5) / 2, (2 * s 0 - s 1 - 7) / 4, ?_⟩
      ext i; fin_cases i <;> simp <;> omega
  constructor
  · intro hx
    have hx' : x ∈ AddSubmonoid.closure (E28 ∪ A28) := S28_def ▸ hx
    induction hx' using AddSubmonoid.closure_induction with
    | mem z hz =>
      rcases hz with hzE | hzA
      · rw [mem_E28_iff, List.mem_cons, List.mem_singleton] at hzE
        rcases hzE with h | h <;> [left; left] <;>
          (have hz0 := congrArg Prod.fst h; have hz1 := congrArg Prod.snd h; omega)
      · rw [mem_A28_iff, List.mem_cons, List.mem_cons, List.mem_singleton] at hzA
        rcases hzA with h | h | h
        · right; left; have hz0 := congrArg Prod.fst h; have hz1 := congrArg Prod.snd h; omega
        · right; right; left
          have hz0 := congrArg Prod.fst h; have hz1 := congrArg Prod.snd h; omega
        · right; right; right
          have hz0 := congrArg Prod.fst h; have hz1 := congrArg Prod.snd h; omega
    | zero => left; simp
    | add u v _ _ hu hv =>
      have add_cond : ∀ (u₀ u₁ v₀ v₁ : ℕ),
          ((u₁ ≤ 2 * u₀ ∧ (2 * u₀ - u₁) % 4 = 0) ∨
            (3 ≤ u₁ ∧ 5 + u₁ ≤ 2 * u₀ ∧ (2 * u₀ - u₁) % 4 = 1) ∨
            (4 ≤ u₁ ∧ 6 + u₁ ≤ 2 * u₀ ∧ (2 * u₀ - u₁) % 4 = 2) ∨
            (5 ≤ u₁ ∧ 7 + u₁ ≤ 2 * u₀ ∧ (2 * u₀ - u₁) % 4 = 3)) →
          ((v₁ ≤ 2 * v₀ ∧ (2 * v₀ - v₁) % 4 = 0) ∨
            (3 ≤ v₁ ∧ 5 + v₁ ≤ 2 * v₀ ∧ (2 * v₀ - v₁) % 4 = 1) ∨
            (4 ≤ v₁ ∧ 6 + v₁ ≤ 2 * v₀ ∧ (2 * v₀ - v₁) % 4 = 2) ∨
            (5 ≤ v₁ ∧ 7 + v₁ ≤ 2 * v₀ ∧ (2 * v₀ - v₁) % 4 = 3)) →
          ((v₁ + u₁ ≤ 2 * (v₀ + u₀) ∧ (2 * (v₀ + u₀) - (v₁ + u₁)) % 4 = 0) ∨
            (3 ≤ v₁ + u₁ ∧ 5 + (v₁ + u₁) ≤ 2 * (v₀ + u₀) ∧
              (2 * (v₀ + u₀) - (v₁ + u₁)) % 4 = 1) ∨
            (4 ≤ v₁ + u₁ ∧ 6 + (v₁ + u₁) ≤ 2 * (v₀ + u₀) ∧
              (2 * (v₀ + u₀) - (v₁ + u₁)) % 4 = 2) ∨
            (5 ≤ v₁ + u₁ ∧ 7 + (v₁ + u₁) ≤ 2 * (v₀ + u₀) ∧
              (2 * (v₀ + u₀) - (v₁ + u₁)) % 4 = 3)) := by
        intro a b c d hab hcd; omega
      simpa only [Pi.add_apply, add_comm (u 0) (v 0), add_comm (u 1) (v 1)] using
        add_cond (u 0) (u 1) (v 0) (v 1) (hu (S28_def ▸ ‹_›)) (hv (S28_def ▸ ‹_›))
  · intro h
    rcases mod4_cases x h with
      ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
    · exact S28.add_mem (S28.nsmul_mem (mem_S28_of_e (by decide)) a)
        (S28.nsmul_mem (mem_S28_of_e (by decide)) b)
    · exact S28.add_mem (S28.add_mem (S28.nsmul_mem (mem_S28_of_e (by decide)) a)
        (S28.nsmul_mem (mem_S28_of_e (by decide)) b)) (mem_S28_of_a (by decide))
    · exact S28.add_mem (S28.add_mem (S28.nsmul_mem (mem_S28_of_e (by decide)) a)
        (S28.nsmul_mem (mem_S28_of_e (by decide)) b)) (mem_S28_of_a (by decide))
    · exact S28.add_mem (S28.add_mem (S28.nsmul_mem (mem_S28_of_e (by decide)) a)
        (S28.nsmul_mem (mem_S28_of_e (by decide)) b)) (mem_S28_of_a (by decide))

/-- Convex body equivalence (line 654): `S28` equals
`{0} ∪ ⋃_{k ≥ 1} (k • conv{(1,2), (2,0), (6/5, 9/10)} ∩ ℕ²)`. -/
theorem mem_S28_iff_convexBody (x : Fin 2 → ℕ) :
    x ∈ S28 ↔ x = 0 ∨ ∃ k : ℕ, 1 ≤ k ∧
      2 * x 0 + x 1 ≤ 4 * k ∧ 18 * k ≤ 9 * x 0 + 8 * x 1 ∧ 30 * k ≤ 22 * x 0 + 4 * x 1 := by
  rw [mem_S28_iff]
  constructor
  · rintro (⟨h1, hmod⟩ | ⟨h1, h2, hmod⟩ | ⟨h1, h2, hmod⟩ | ⟨h1, h2, hmod⟩)
    · by_cases hx0 : x = 0
      · exact Or.inl hx0
      · right
        have hpos : 0 < 2 * x 0 + x 1 := by
          by_contra h0
          exact hx0 (by ext i; fin_cases i <;> simp <;> omega)
        refine ⟨(2 * x 0 + x 1 + 3) / 4, by omega, by omega, by omega, by omega⟩
    · exact Or.inr ⟨(2 * x 0 + x 1 + 3) / 4, by omega, by omega, by omega, by omega⟩
    · exact Or.inr ⟨(2 * x 0 + x 1 + 3) / 4, by omega, by omega, by omega, by omega⟩
    · exact Or.inr ⟨(2 * x 0 + x 1 + 3) / 4, by omega, by omega, by omega, by omega⟩
  · rintro (rfl | ⟨k, hk, hU, hL1, hL2⟩)
    · left; simp
    · have hr : (2 * x 0 - x 1) % 4 = 0 ∨ (2 * x 0 - x 1) % 4 = 1 ∨
          (2 * x 0 - x 1) % 4 = 2 ∨ (2 * x 0 - x 1) % 4 = 3 := by omega
      rcases hr with hr | hr | hr | hr
      · left; exact ⟨by omega, hr⟩
      · right; left; exact ⟨by omega, by omega, hr⟩
      · right; right; left; exact ⟨by omega, by omega, hr⟩
      · right; right; right; exact ⟨by omega, by omega, hr⟩

/-- `multSet S28 = E28` and `extraGensSet S28 = A28`. -/
theorem multSet_extraGensSet_S28 :
    multSet S28 = E28 ∧ extraGensSet S28 = A28 := by
  have hint : (intCone (S28 : Set (Fin 2 → ℕ)) : Set (Fin 2 → ℕ)) =
      {x : Fin 2 → ℕ | x 1 ≤ 2 * x 0} := by
    refine le_antisymm ?_ ?_
    · rw [intCone_def, realCone_def]
      intro x hx
      change x ∈ (PointedCone.hull ℝ (natToReal 2 '' (S28 : Set (Fin 2 → ℕ)))).latticePoints
        (natToReal 2) at hx
      rw [PointedCone.mem_latticePoints] at hx
      have hnn : ∀ y ∈ PointedCone.hull ℝ (natToReal 2 '' (S28 : Set (Fin 2 → ℕ))),
          y 1 ≤ 2 * y 0 := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem v hv =>
          obtain ⟨s, hs, rfl⟩ := hv
          change s ∈ S28 at hs
          rw [mem_S28_iff] at hs
          simp only [natToReal_apply]
          have : s 1 ≤ 2 * s 0 := by omega
          exact_mod_cast this
        | zero => simp
        | add _ _ _ _ ha hb => simp only [Pi.add_apply]; linarith
        | smul c _ _ ha =>
          simp only [← Nonneg.coe_smul, Pi.smul_apply, smul_eq_mul]
          nlinarith [c.2, ha]
      have hx_le := hnn _ hx
      simp only [natToReal_apply] at hx_le
      change x 1 ≤ 2 * x 0
      exact_mod_cast hx_le
    · intro x hx
      rw [SetLike.mem_coe, mem_intCone_iff_exists_pos_nsmul]
      refine ⟨4, by decide, ?_⟩
      change x 1 ≤ 2 * x 0 at hx
      have hvec : 4 • x = (2 * x 1) • ![1, 2] + (2 * x 0 - x 1) • ![2, 0] := by
        ext i; fin_cases i <;> simp <;> omega
      change 4 • x ∈ AddSubmonoid.closure (S28 : Set (Fin 2 → ℕ))
      rw [hvec, AddSubmonoid.closure_eq]
      exact S28.add_mem (S28.nsmul_mem (mem_S28_of_e (by decide)) _)
        (S28.nsmul_mem (mem_S28_of_e (by decide)) _)
  have hmult : multSet S28 = E28 := by
    ext x
    rw [mem_multSet_iff]
    constructor
    · rintro ⟨hxS, hx0, hmin⟩
      by_contra hnotE
      have hx0' : 0 < x 0 + x 1 := by
        by_contra hzero
        exact hx0 (by ext i; fin_cases i <;> simp <;> omega)
      rw [mem_S28_iff] at hxS
      have hstep : ∃ e : ℕ × ℕ, e ∈ e28Pairs ∧ e.1 ≤ x 0 ∧ e.2 ≤ x 1 ∧
          (x 1 - e.2) ≤ 2 * (x 0 - e.1) ∧ (e.1, e.2) ≠ (x 0, x 1) := by
        rcases hxS with ⟨h1, hmod⟩ | ⟨h1, h2, hmod⟩ | ⟨h1, h2, hmod⟩ | ⟨h1, h2, hmod⟩
        · by_cases h12 : 2 ≤ x 1 ∧ 1 ≤ x 0
          · refine ⟨(1, 2), by decide, by omega, by omega, by omega, fun h ↦ hnotE ?_⟩
            rw [mem_E28_iff, List.mem_cons, List.mem_singleton]
            exact Or.inl h.symm
          · refine ⟨(2, 0), by decide, by dsimp; omega, by dsimp; omega, by dsimp; omega,
              fun h ↦ hnotE ?_⟩
            rw [mem_E28_iff, List.mem_cons, List.mem_singleton]
            exact Or.inr h.symm
        · exact ⟨(1, 2), by decide, by dsimp; omega, by dsimp; omega, by dsimp; omega,
            fun h ↦ by have := congrArg Prod.snd h; simp at this; omega⟩
        · exact ⟨(1, 2), by decide, by dsimp; omega, by dsimp; omega, by dsimp; omega,
            fun h ↦ by have := congrArg Prod.snd h; simp at this; omega⟩
        · exact ⟨(1, 2), by decide, by dsimp; omega, by dsimp; omega, by dsimp; omega,
            fun h ↦ by have := congrArg Prod.snd h; simp at this; omega⟩
      obtain ⟨e, heE, he1, he2, hc, hne⟩ := hstep
      have he_ne0 : ![e.1, e.2] ≠ 0 := fun h0 ↦ by
        have hbad : ∀ p ∈ e28Pairs, p ≠ (0, 0) := by decide
        exact hbad e heE (Prod.ext (congrFun h0 0) (congrFun h0 1))
      have heq := hmin ![e.1, e.2] (mem_S28_of_e heE) he_ne0
        (leMonoid_iff.mpr ⟨![x 0 - e.1, x 1 - e.2],
          by change ![x 0 - e.1, x 1 - e.2] ∈ (intCone (S28 : Set (Fin 2 → ℕ)) : Set _);
             rw [hint]; simpa using hc,
          by ext i; fin_cases i <;> simp <;> omega⟩)
      exact hne (Prod.ext (congrFun heq 0) (congrFun heq 1))
    · intro hxE
      have hxb : (x 0 = 1 ∧ x 1 = 2) ∨ (x 0 = 2 ∧ x 1 = 0) := by
        rw [mem_E28_iff] at hxE
        simpa [Prod.ext_iff] using hxE
      refine ⟨S28_def ▸ AddSubmonoid.subset_closure (Or.inl hxE), fun h0 ↦ by
        rcases hxb with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> [have := congrFun h0 0; have := congrFun h0 0] <;>
          simp at this <;> omega,
        fun y hy hy0 hle ↦ ?_⟩
      obtain ⟨c, hcC, hsum⟩ := leMonoid_iff.mp hle
      have hcC' : c ∈ (intCone (S28 : Set (Fin 2 → ℕ)) : Set (Fin 2 → ℕ)) := hcC
      rw [hint] at hcC'
      have hc1 : c 1 ≤ 2 * c 0 := hcC'
      rw [mem_S28_iff] at hy
      have hc0 : y 0 + c 0 = x 0 := by simpa using congrFun hsum 0
      have hc1' : y 1 + c 1 = x 1 := by simpa using congrFun hsum 1
      have hy01 : y 0 = 0 → y 1 ≠ 0 := fun h0 h1 ↦ hy0 (by ext i; fin_cases i <;> simp [h0, h1])
      rcases hxb with ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩
      · have hy_le : y 0 ≤ 1 ∧ y 1 ≤ 2 := ⟨by omega, by omega⟩
        have hy_zero : ¬ (y 0 = 0 ∧ y 1 = 0) := fun h ↦ hy01 h.1 h.2
        have heq : y 0 = 1 ∧ y 1 = 2 := by
          rcases hy with ⟨h1, hmod⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
          · omega
          · omega
          · omega
          · omega
        ext i; fin_cases i <;> simp [heq.1, heq.2, hx0, hx1]
      · have hy_le : y 0 ≤ 2 ∧ y 1 = 0 := ⟨by omega, by omega⟩
        have hy_zero : ¬ (y 0 = 0 ∧ y 1 = 0) := fun h ↦ hy01 h.1 h.2
        have hy0_eq : y 0 = 2 := by rw [hy_le.2] at hy; omega
        ext i; fin_cases i <;> simp [hy0_eq, hy_le.2, hx0, hx1]
  have hmsg : msgSet S28 = E28 ∪ A28 := by
    refine Set.Subset.antisymm (msgSet_subset_of_closure_eq S28_def.symm) ?_
    rintro x (hxE | hxA)
    · exact multSet_subset_msgSet S28 (hmult ▸ hxE)
    · have hxb : (x 0 = 4 ∧ x 1 = 3) ∨ (x 0 = 5 ∧ x 1 = 4) ∨ (x 0 = 6 ∧ x 1 = 5) := by
        rw [mem_A28_iff] at hxA
        simpa [Prod.ext_iff] using hxA
      refine mem_msgSet_iff.mpr ⟨S28_def ▸ AddSubmonoid.subset_closure (Or.inr hxA),
        fun h0 ↦ by have := congrFun h0 0; rcases hxb with h | h | h <;> simp at this <;> omega,
        fun y hy hy0 hle ↦ ?_⟩
      obtain ⟨c, hcS, hsum⟩ := leMonoid_iff.mp hle
      rw [mem_S28_iff] at hy hcS
      have hc0 : y 0 + c 0 = x 0 := by simpa using congrFun hsum 0
      have hc1 : y 1 + c 1 = x 1 := by simpa using congrFun hsum 1
      have hy01 : y 0 = 0 → y 1 ≠ 0 := fun h0 h1 ↦ hy0 (by ext i; fin_cases i <;> simp [h0, h1])
      have hy_val : y 0 = x 0 ∧ y 1 = x 1 := by
        rcases hxb with ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩
        all_goals omega
      ext i; fin_cases i <;> simp [hy_val.1, hy_val.2]
  refine ⟨hmult, ?_⟩
  rw [extraGensSet_def, hmsg, hmult]
  ext x
  simp only [Set.mem_sdiff, Set.mem_union]
  constructor
  · rintro ⟨hE | hA, hnE⟩
    · exact (hnE hE).elim
    · exact hA
  · intro hA
    refine ⟨Or.inr hA, fun hE ↦ ?_⟩
    have h1 : ∀ p ∈ a28Pairs, p ∉ e28Pairs := by decide
    exact h1 (x 0, x 1) hA hE

/-- `S28` is simplicial (`IsSimplicialStrongWithCardMult`), special strong (`IsSpecialStrong`),
and Cohen–Macaulay (`TauCeti.Ring.IsCohenMacaulay (AddMonoidAlgebra k S28)`) over any field `k`. -/
theorem example28_properties (k : Type*) [Field k] :
    IsSimplicialStrongWithCardMult S28 fg_S28 ∧
      IsSpecialStrong S28 ∧
      TauCeti.Ring.IsCohenMacaulay (AddMonoidAlgebra k S28) := by
  have ⟨hmult, hextra⟩ := multSet_extraGensSet_S28
  have hSS : IsSpecialStrong S28 := by
    rw [isSpecialStrong_iff_forall_extraGens fg_S28, hmult, hextra]
    intro a₁ ha₁ a₂ ha₂
    have ha₁' : (a₁ 0 = 4 ∧ a₁ 1 = 3) ∨ (a₁ 0 = 5 ∧ a₁ 1 = 4) ∨ (a₁ 0 = 6 ∧ a₁ 1 = 5) := by
      rw [mem_A28_iff] at ha₁
      simpa [Prod.ext_iff] using ha₁
    have ha₂' : (a₂ 0 = 4 ∧ a₂ 1 = 3) ∨ (a₂ 0 = 5 ∧ a₂ 1 = 4) ∨ (a₂ 0 = 6 ∧ a₂ 1 = 5) := by
      rw [mem_A28_iff] at ha₂
      simpa [Prod.ext_iff] using ha₂
    refine ⟨![1, 2], (mem_E28_iff _).mpr (by decide), leMonoid_iff.mpr
      ⟨![a₁ 0 + a₂ 0 - 1, a₁ 1 + a₂ 1 - 2], ?_, by ext i; fin_cases i <;> simp <;> omega⟩⟩
    rw [mem_S28_iff]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  have hE_finset : mult S28 fg_S28 = {![1, 2], ![2, 0]} := by
    ext x
    simp only [mem_mult_iff, hmult, Finset.mem_insert, Finset.mem_singleton, mem_E28_iff,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h | h) <;> [left; right] <;>
        (ext i; fin_cases i <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h])
    · rintro (rfl | rfl) <;> simp
  have hne12 : (![1, 2] : Fin 2 → ℕ) ≠ ![2, 0] := fun h ↦ by have := congrFun h 0; simp at this
  have hcard : (mult S28 fg_S28).card = 2 := by
    rw [hE_finset, Finset.card_pair hne12]
  have hindep : LinearIndependent ℚ (fun e : ↥(mult S28 fg_S28) ↦ natToRat 2 e.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc e
    let e1 : ↥(mult S28 fg_S28) := ⟨![1, 2], by rw [hE_finset]; simp⟩
    let e2 : ↥(mult S28 fg_S28) := ⟨![2, 0], by rw [hE_finset]; simp⟩
    have huniv : (Finset.univ : Finset ↥(mult S28 fg_S28)) = {e1, e2} := by
      ext y; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hy : y.1 = ![1, 2] ∨ y.1 = ![2, 0] := by
        have hy_mem : (y : Fin 2 → ℕ) ∈ mult S28 fg_S28 := y.2
        simpa [hE_finset] using hy_mem
      rcases hy with hy1 | hy2
      · left; exact Subtype.ext hy1
      · right; exact Subtype.ext hy2
    have hne12' : e1 ≠ e2 := fun h ↦ hne12 (congrArg Subtype.val h)
    rw [huniv, Finset.sum_pair hne12'] at hc
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, e1, e2,
      natToRat_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    norm_num at h0 h1
    have hc1 : c e1 = 0 := by linarith
    have hc2 : c e2 = 0 := by linarith
    have he_cases : e = e1 ∨ e = e2 := by
      have := (Finset.mem_insert.mp (huniv ▸ Finset.mem_univ e : e ∈ ({e1, e2} : Finset _)))
      simpa using this
    rcases he_cases with rfl | rfl <;> assumption
  have hspan : ∀ s ∈ S28, ∃ N : ℕ, 0 < N ∧ N • s ∈ AddSubmonoid.closure (multSet S28) := by
    intro s hs
    refine ⟨4, by decide, ?_⟩
    rw [hmult]
    have hsub : s 1 ≤ 2 * s 0 := by rw [mem_S28_iff] at hs; omega
    have hvec : 4 • s = (2 * s 1) • ![1, 2] + (2 * s 0 - s 1) • ![2, 0] := by
      ext i; fin_cases i <;> simp <;> omega
    rw [hvec]
    exact (AddSubmonoid.closure E28).add_mem
      ((AddSubmonoid.closure E28).nsmul_mem
        (AddSubmonoid.subset_closure ((mem_E28_iff _).mpr (by decide))) _)
      ((AddSubmonoid.closure E28).nsmul_mem
        (AddSubmonoid.subset_closure ((mem_E28_iff _).mpr (by decide))) _)
  have hsimp : IsSimplicialStrongWithCardMult S28 fg_S28 :=
    isSimplicialStrongWithCardMult_iff.mpr ⟨hcard, hindep, hspan⟩
  have hCM : TauCeti.Ring.IsCohenMacaulay (AddMonoidAlgebra k S28) := by
    let eFun : Fin 2 → S28 :=
      ![⟨![1, 2], mem_S28_of_e (by decide)⟩, ⟨![2, 0], mem_S28_of_e (by decide)⟩]
    let alg := AddMonoidAlgebra.simplicialAlgHom k eFun
    let _ : Algebra (MvPolynomial (Fin 2) k) (AddMonoidAlgebra k S28) := alg.toRingHom.toAlgebra
    let W : Fin 4 → S28 := ![
      ⟨0, S28.zero_mem⟩,
      ⟨![4, 3], mem_S28_of_a (by decide)⟩,
      ⟨![5, 4], mem_S28_of_a (by decide)⟩,
      ⟨![6, 5], mem_S28_of_a (by decide)⟩]
    let v : Fin 4 → AddMonoidAlgebra k S28 := fun j ↦ AddMonoidAlgebra.single (W j) 1
    have hsmul (P : MvPolynomial (Fin 2) k) (f : AddMonoidAlgebra k S28) : P • f = alg P * f := rfl
    have hmon (d : Fin 2 →₀ ℕ) (r : k) : alg (MvPolynomial.monomial d r) =
        AddMonoidAlgebra.single (d 0 • eFun 0 + d 1 • eFun 1) r := by
      rw [AddMonoidAlgebra.simplicialAlgHom_monomial, Fin.sum_univ_two]
    have hv0_gen (d : Fin 2 →₀ ℕ) (j : Fin 4) :
        ((d 0 • eFun 0 + d 1 • eFun 1 + W j : S28) : Fin 2 → ℕ) 0 =
          d 0 + 2 * d 1 + (W j).1 0 := by
      simp [eFun]; ring
    have hv1_gen (d : Fin 2 →₀ ℕ) (j : Fin 4) :
        ((d 0 • eFun 0 + d 1 • eFun 1 + W j : S28) : Fin 2 → ℕ) 1 =
          2 * d 0 + (W j).1 1 := by
      simp [eFun]; ring
    have h_mod_eq (d : Fin 2 →₀ ℕ) (j : Fin 4) :
        (2 * ((d 0 • eFun 0 + d 1 • eFun 1 + W j : S28) : Fin 2 → ℕ) 0 -
          ((d 0 • eFun 0 + d 1 • eFun 1 + W j : S28) : Fin 2 → ℕ) 1) % 4 = j.1 := by
      have hrem : (2 * (W j).1 0 - (W j).1 1) % 4 = j.1 := by fin_cases j <;> decide
      have hw_le : (W j).1 1 ≤ 2 * (W j).1 0 := by fin_cases j <;> decide
      have hj4 : j.1 < 4 := j.2
      rw [hv0_gen, hv1_gen]; omega
    have h_alg_inj : Function.Injective (fun d : Fin 2 →₀ ℕ ↦ d 0 • eFun 0 + d 1 • eFun 1) := by
      intro d₁ d₂ h
      have hval := congrArg Subtype.val h
      have h0 := congrFun hval 0; have h1 := congrFun hval 1
      simp only [AddSubmonoid.coe_add, AddSubmonoidClass.coe_nsmul, eFun, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one, mul_zero, add_zero] at h0 h1
      ext i; fin_cases i <;> simp <;> omega
    have h_decomp_inj {d d' : Fin 2 →₀ ℕ} {j j' : Fin 4}
        (h : d 0 • eFun 0 + d 1 • eFun 1 + W j = d' 0 • eFun 0 + d' 1 • eFun 1 + W j') :
        d = d' ∧ j = j' := by
      have hj : j = j' := Fin.ext ((h_mod_eq d j).symm.trans (by rw [h]; exact h_mod_eq d' j'))
      subst hj
      have hsub : d 0 • eFun 0 + d 1 • eFun 1 = d' 0 • eFun 0 + d' 1 • eFun 1 := by
        apply Subtype.ext
        have hval := congrArg Subtype.val h
        have h0 := congrFun hval 0; have h1 := congrFun hval 1
        simp only [AddSubmonoid.coe_add, Pi.add_apply] at h0 h1
        ext i; fin_cases i <;> [exact add_right_cancel h0; exact add_right_cancel h1]
      exact ⟨h_alg_inj hsub, rfl⟩
    have hli : LinearIndependent (MvPolynomial (Fin 2) k) v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j₀
      ext d
      let tgt : S28 := d 0 • eFun 0 + d 1 • eFun 1 + W j₀
      have hsum : (∑ j : Fin 4, alg (c j) * v j).coeff tgt = 0 := by
        have := congrArg (fun f : AddMonoidAlgebra k S28 ↦ f.coeff tgt) hc
        simpa [hsmul, AddMonoidAlgebra.coeff_zero] using this
      rw [AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply] at hsum
      have hterm (j : Fin 4) : (alg (c j) * v j).coeff tgt =
          if j = j₀ then (c j).coeff d else 0 := by
        have hcj : alg (c j) = ∑ d' ∈ (c j).support,
            alg (MvPolynomial.monomial d' ((c j).coeff d')) := by
          rw [← map_sum, ← (c j).as_sum]
        rw [hcj, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum,
          Finset.sum_apply]
        have hmon_t (d' : Fin 2 →₀ ℕ) : (alg (MvPolynomial.monomial d' ((c j).coeff d')) *
            v j).coeff tgt = if d' = d ∧ j = j₀ then (c j).coeff d' else 0 := by
          dsimp only [v]
          rw [hmon, AddMonoidAlgebra.single_mul_single, mul_one, AddMonoidAlgebra.coeff_single,
            Finsupp.single_apply]
          split_ifs with h1 h2 h2
          · rfl
          · exfalso; exact h2 (h_decomp_inj h1)
          · exfalso; exact h1 (by rw [h2.1, h2.2])
          · rfl
        simp_rw [hmon_t]
        by_cases hj : j = j₀
        · simp only [hj, and_true, ↓reduceIte]
          rw [Finset.sum_ite_eq']
          split_ifs with hd
          · rfl
          · exact (not_not.mp (MvPolynomial.mem_support_iff.not.mp hd)).symm
        · simp [hj]
      simp_rw [hterm] at hsum
      rw [Finset.sum_ite_eq'] at hsum
      simpa using hsum
    have hsp : ⊤ ≤ Submodule.span (MvPolynomial (Fin 2) k) (Set.range v) := by
      intro y hy_top
      revert hy_top
      induction y using AddMonoidAlgebra.induction_linear with
      | zero => intro _; exact Submodule.zero_mem _
      | add y z hy hz => intro _; exact Submodule.add_mem _ (hy trivial) (hz trivial)
      | single s r =>
        intro _
        have hs := s.2
        rw [mem_S28_iff] at hs
        have hex : ∃ (d : Fin 2 →₀ ℕ) (j : Fin 4),
            s = d 0 • eFun 0 + d 1 • eFun 1 + W j := by
          rcases hs with ⟨h1, hmod⟩ | ⟨h1, h2, hmod⟩ | ⟨h1, h2, hmod⟩ | ⟨h1, h2, hmod⟩
          · refine ⟨Finsupp.equivFunOnFinite.symm ![s.1 1 / 2, (2 * s.1 0 - s.1 1) / 4], 0, ?_⟩
            apply Subtype.ext; ext i; fin_cases i <;> simp [eFun, W] <;> omega
          · refine ⟨Finsupp.equivFunOnFinite.symm ![(s.1 1 - 3) / 2, (2 * s.1 0 - s.1 1 - 5) / 4],
              1, ?_⟩
            apply Subtype.ext; ext i; fin_cases i <;> simp [eFun, W] <;> omega
          · refine ⟨Finsupp.equivFunOnFinite.symm ![(s.1 1 - 4) / 2, (2 * s.1 0 - s.1 1 - 6) / 4],
              2, ?_⟩
            apply Subtype.ext; ext i; fin_cases i <;> simp [eFun, W] <;> omega
          · refine ⟨Finsupp.equivFunOnFinite.symm ![(s.1 1 - 5) / 2, (2 * s.1 0 - s.1 1 - 7) / 4],
              3, ?_⟩
            apply Subtype.ext; ext i; fin_cases i <;> simp [eFun, W] <;> omega
        obtain ⟨d, j, rfl⟩ := hex
        have hsingle : AddMonoidAlgebra.single (d 0 • eFun 0 + d 1 • eFun 1 + W j) r =
            MvPolynomial.monomial d r • v j := by
          rw [hsmul, hmon]; dsimp only [v]; rw [AddMonoidAlgebra.single_mul_single, mul_one]
        rw [hsingle]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    let B_basis : Module.Basis (Fin 4) (MvPolynomial (Fin 2) k) (AddMonoidAlgebra k S28) :=
      Module.Basis.mk hli hsp
    exact AddMonoidAlgebra.isCohenMacaulay_of_moduleFinite_free eFun
      (Module.Finite.of_basis B_basis) (Module.Free.of_basis B_basis)
  exact ⟨hsimp, hSS, hCM⟩

/-- The Betti degrees of `S28` (Proposition `\ref{CM_simplicial_strong}` applied to Example at
lines 653–660) are precisely `{(8,6), (9,7), (10,8), (11,9), (12,10)}`. -/
theorem example28_bettiDegrees (k : Type*) [Field k] :
    {m : Fin 2 → ℕ | ToricIdeal.IsBettiDegree (genVec S28 fg_S28) m} =
      {![8, 6], ![9, 7], ![10, 8], ![11, 9], ![12, 10]} := by
  have ⟨hsimp, hSS, hCM⟩ := example28_properties k
  have ⟨_, hextra⟩ := multSet_extraGensSet_S28
  rw [bettiDegrees_of_cohenMacaulay_simplicial_strong fg_S28 hsimp hSS.isStrong hCM]
  have hnot_ap : ∀ a ∈ extraGensSet S28, 2 • a ∉ apSet S28 (multSet S28) := fun a ha hap ↦ by
    have ha_m := mem_msgSet_iff.mp (mem_extraGensSet_iff.mp ha).1
    obtain ⟨e, he_mult, hle⟩ := (isSpecialStrong_iff.mp hSS) a ha_m.1 ha_m.2.1 a ha_m.1 ha_m.2.1
    rw [← two_nsmul] at hle
    exact (mem_apSet_iff.mp hap).2 e he_mult hle
  ext m
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ((⟨a₁, ha₁, a₂, ha₂, hne, rfl⟩ | ⟨a, ha, _, rfl⟩) | ⟨a, ha, hap, _⟩)
    · rw [hextra, mem_A28_iff] at ha₁ ha₂
      have ha₁' : (a₁ 0 = 4 ∧ a₁ 1 = 3) ∨ (a₁ 0 = 5 ∧ a₁ 1 = 4) ∨ (a₁ 0 = 6 ∧ a₁ 1 = 5) := by
        simpa [Prod.ext_iff] using ha₁
      have ha₂' : (a₂ 0 = 4 ∧ a₂ 1 = 3) ∨ (a₂ 0 = 5 ∧ a₂ 1 = 4) ∨ (a₂ 0 = 6 ∧ a₂ 1 = 5) := by
        simpa [Prod.ext_iff] using ha₂
      have hm_eq : (a₁ + a₂ = ![9, 7] ∨ a₁ + a₂ = ![10, 8] ∨ a₁ + a₂ = ![11, 9]) := by
        rcases ha₁' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rcases ha₂' with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact (hne (by ext i; fin_cases i <;> simp [Fin.isValue] <;> omega)).elim
        · left; ext i; fin_cases i <;> simp <;> omega
        · right; left; ext i; fin_cases i <;> simp <;> omega
        · left; ext i; fin_cases i <;> simp <;> omega
        · exact (hne (by ext i; fin_cases i <;> simp [Fin.isValue] <;> omega)).elim
        · right; right; ext i; fin_cases i <;> simp <;> omega
        · right; left; ext i; fin_cases i <;> simp <;> omega
        · right; right; ext i; fin_cases i <;> simp <;> omega
        · exact (hne (by ext i; fin_cases i <;> simp [Fin.isValue] <;> omega)).elim
      tauto
    · rw [hextra, mem_A28_iff] at ha
      have ha' : (a 0 = 4 ∧ a 1 = 3) ∨ (a 0 = 5 ∧ a 1 = 4) ∨ (a 0 = 6 ∧ a 1 = 5) := by
        simpa [Prod.ext_iff] using ha
      rcases ha' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; ext i; fin_cases i <;> simp <;> omega
      · right; right; left; ext i; fin_cases i <;> simp <;> omega
      · right; right; right; right; ext i; fin_cases i <;> simp <;> omega
    · exact (hnot_ap a ha hap).elim
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · left; right; refine ⟨![4, 3], ?_, hnot_ap _ ?_, by decide⟩ <;>
        · rw [hextra, mem_A28_iff]; decide
    · left; left; refine ⟨![4, 3], ?_, ![5, 4], ?_, ?_, by decide⟩
      · rw [hextra, mem_A28_iff]; decide
      · rw [hextra, mem_A28_iff]; decide
      · intro h; have := congrFun h 0; simp at this
    · left; right; refine ⟨![5, 4], ?_, hnot_ap _ ?_, by decide⟩ <;>
        · rw [hextra, mem_A28_iff]; decide
    · left; left; refine ⟨![5, 4], ?_, ![6, 5], ?_, ?_, by decide⟩
      · rw [hextra, mem_A28_iff]; decide
      · rw [hextra, mem_A28_iff]; decide
      · intro h; have := congrFun h 0; simp at this
    · left; right; refine ⟨![6, 5], ?_, hnot_ap _ ?_, by decide⟩ <;>
        · rw [hextra, mem_A28_iff]; decide

end Papers.arxiv_2606_28420

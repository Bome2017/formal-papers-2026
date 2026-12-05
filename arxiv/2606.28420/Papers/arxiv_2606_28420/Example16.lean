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

public import Papers.arxiv_2606_28420.Example11

import Mathlib.Tactic.FinCases
import TauCeti.Geometry.Convex.Cone.Face.Exposed

/-!
# Cone $\mathcal{C}(E_{13})$ and Example at Lines 364–367 (`rayDeformSemigroup`)

Formalizes the multiplicity set $E_{13} = \{(2,1), (4,1), (5,1), (6,4), (7,1)\}$, the H-cone
description of $\mathcal{C}(E_{13})$, the gap set $\{(3,1), (3,2), (6,1)\}$ and genus $3$ of
$R(E_{13})$, and the Example at lines 364–367 applying Proposition `\ref{EconAlgunRayoNoCompleto}`
along the extremal ray $\tau = \mathbb{Q}_{\ge 0}(3, 2)$ with $\tilde{g} = 3$ to obtain
$T = R(E_{13}) \setminus \{(9, 6), (15, 10)\} \in \mathcal{ST}(E_{13})$ of genus $5$.

## Source correspondence

- `Strong_arXiv.tex`, Section 4 (lines 301–303, setup for Example `\ref{ejemploTree}`) and
  Section 5 (lines 364–367).

## Formalization Notes

None for the statements formalized in this module.
-/

public section

namespace Papers.arxiv_2606_28420

open Algebra Function PointedCone

private def e13Pairs : List (ℕ × ℕ) :=
  [(2, 1), (4, 1), (5, 1), (6, 4), (7, 1)]

/-- Multiplicity set $E_{13} = \{(2,1), (4,1), (5,1), (6,4), (7,1)\}$ (Examples at L301 & L364). -/
def E13 : Set (Fin 2 → ℕ) := {x | (x 0, x 1) ∈ e13Pairs}

theorem mem_E13_iff (x : Fin 2 → ℕ) :
    x ∈ E13 ↔ (x 0, x 1) ∈ [(2, 1), (4, 1), (5, 1), (6, 4), (7, 1)] := by
  rw [E13, e13Pairs]; rfl

theorem mem_intCone_E13_iff (x : Fin 2 → ℕ) :
    x ∈ intCone E13 ↔ 3 * x 1 ≤ 2 * x 0 ∧ x 0 ≤ 7 * x 1 := by
  have hiff := mem_intCone_twoRay_iff (r₀ := ![7, 1]) (r₁ := ![6, 4])
    (a₀ := 6) (b₀ := 4) (a₁ := 1) (b₁ := 7) (D := 22)
    ((mem_E13_iff _).mpr (by decide)) ((mem_E13_iff _).mpr (by decide)) (by decide)
    (fun e he ↦ by
      rw [mem_E13_iff] at he
      have : ∀ p ∈ [(2, 1), (4, 1), (5, 1), (6, 4), (7, 1)],
          6 * p.2 ≤ 4 * p.1 ∧ 1 * p.1 ≤ 7 * p.2 := by decide
      exact this (e 0, e 1) he)
    (fun y h0 h1 ↦ by
      ext i; fin_cases i <;> simp <;> omega) x
  rw [hiff]
  omega

/-- Exact membership predicate for `bigSemigroup E13`:
`x = 0 ∨ (x ∈ C₁₃ ∧ x ∉ {(3,1),(3,2),(6,1)})`. -/
theorem mem_bigSemigroup_E13_iff (x : Fin 2 → ℕ) :
    x ∈ bigSemigroup E13 ↔
      x = 0 ∨ (3 * x 1 ≤ 2 * x 0 ∧ x 0 ≤ 7 * x 1 ∧
        x ≠ ![3, 1] ∧ x ≠ ![3, 2] ∧ x ≠ ![6, 1]) := by
  constructor
  · intro hx
    rcases mem_bigSemigroup_iff.mp hx with rfl | ⟨e, he, c, hc, rfl⟩
    · exact Or.inl rfl
    · right
      rw [mem_intCone_E13_iff] at hc
      have he_cone : 3 * e 1 ≤ 2 * e 0 ∧ e 0 ≤ 7 * e 1 := by
        have : ∀ p ∈ e13Pairs, 3 * p.2 ≤ 2 * p.1 ∧ p.1 ≤ 7 * p.2 := by decide
        exact this (e 0, e 1) he
      have hdisj_b : ∀ (t : ℕ × ℕ), t ∈ [(3, 1), (3, 2), (6, 1)] →
          ∀ p ∈ e13Pairs, ∀ c0 ≤ 6, ∀ c1 ≤ 4,
          (!(p.1 ≤ 7 && p.2 ≤ 4 && 3 * c1 ≤ 2 * c0 && c0 ≤ 7 * c1 &&
            p.1 + c0 == t.1 && p.2 + c1 == t.2)) = true := by decide
      have hbnd : e 0 ≤ 7 ∧ e 1 ≤ 4 := by
        have : ∀ p ∈ e13Pairs, p.1 ≤ 7 ∧ p.2 ≤ 4 := by decide
        exact this (e 0, e 1) he
      refine ⟨by simp; omega, by simp; omega, ?_, ?_, ?_⟩
      · intro hbad
        have h0 : e 0 + c 0 = 3 := by simpa using congrFun hbad 0
        have h1 : e 1 + c 1 = 1 := by simpa using congrFun hbad 1
        have hchk := hdisj_b (3, 1) (by decide) (e 0, e 1) he (c 0) (by omega) (c 1) (by omega)
        simp [hbnd.1, hbnd.2, hc.1, hc.2, h0, h1] at hchk
      · intro hbad
        have h0 : e 0 + c 0 = 3 := by simpa using congrFun hbad 0
        have h1 : e 1 + c 1 = 2 := by simpa using congrFun hbad 1
        have hchk := hdisj_b (3, 2) (by decide) (e 0, e 1) he (c 0) (by omega) (c 1) (by omega)
        simp [hbnd.1, hbnd.2, hc.1, hc.2, h0, h1] at hchk
      · intro hbad
        have h0 : e 0 + c 0 = 6 := by simpa using congrFun hbad 0
        have h1 : e 1 + c 1 = 1 := by simpa using congrFun hbad 1
        have hchk := hdisj_b (6, 1) (by decide) (e 0, e 1) he (c 0) (by omega) (c 1) (by omega)
        simp [hbnd.1, hbnd.2, hc.1, hc.2, h0, h1] at hchk
  · rintro (rfl | ⟨h0, h1, hn1, hn2, hn3⟩)
    · exact (bigSemigroup E13).zero_mem
    · by_cases hx0 : x = 0
      · subst hx0; exact (bigSemigroup E13).zero_mem
      · have hstep : ∃ e ∈ e13Pairs, e.1 ≤ x 0 ∧ e.2 ≤ x 1 ∧
            3 * (x 1 - e.2) ≤ 2 * (x 0 - e.1) ∧ x 0 - e.1 ≤ 7 * (x 1 - e.2) := by
          by_cases hx12 : 12 ≤ x 0
          · by_cases h21 : 1 ≤ x 1 ∧ 3 * (x 1 - 1) ≤ 2 * (x 0 - 2) ∧ x 0 - 2 ≤ 7 * (x 1 - 1)
            · exact ⟨(2, 1), by decide, by omega, h21.1, h21.2.1, h21.2.2⟩
            · by_cases h71 : 1 ≤ x 1 ∧ 3 * (x 1 - 1) ≤ 2 * (x 0 - 7) ∧ x 0 - 7 ≤ 7 * (x 1 - 1)
              · exact ⟨(7, 1), by decide, by omega, h71.1, h71.2.1, h71.2.2⟩
              · exact ⟨(6, 4), by decide, by omega, by omega, by omega, by omega⟩
          · have hbox : ∀ a ≤ 11, ∀ b ≤ 9,
                (!(!(a == 0 && b == 0) && 3 * b ≤ 2 * a && a ≤ 7 * b &&
                  (a, b) ≠ (3, 1) && (a, b) ≠ (3, 2) && (a, b) ≠ (6, 1)) ||
                  e13Pairs.any (fun e ↦ decide (e.1 ≤ a ∧ e.2 ≤ b ∧
                    3 * (b - e.2) ≤ 2 * (a - e.1) ∧ a - e.1 ≤ 7 * (b - e.2)))) = true := by
              decide
            have hb := hbox (x 0) (by omega) (x 1) (by omega)
            have hx_nz : (x 0 == 0 && x 1 == 0) = false := by
              by_cases hxa : x 0 = 0
              · have hxb : x 1 ≠ 0 := fun h ↦ hx0 (by ext i; fin_cases i <;> simp [hxa, h])
                simp [hxa, hxb]
              · simp [hxa]
            have hp1 : (x 0, x 1) ≠ (3, 1) := fun h ↦
              hn1 (by ext i; fin_cases i <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h])
            have hp2 : (x 0, x 1) ≠ (3, 2) := fun h ↦
              hn2 (by ext i; fin_cases i <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h])
            have hp3 : (x 0, x 1) ≠ (6, 1) := fun h ↦
              hn3 (by ext i; fin_cases i <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h])
            have hchk : e13Pairs.any (fun e ↦ decide (e.1 ≤ x 0 ∧ e.2 ≤ x 1 ∧
                3 * (x 1 - e.2) ≤ 2 * (x 0 - e.1) ∧ x 0 - e.1 ≤ 7 * (x 1 - e.2))) = true := by
              simpa [hx_nz, h0, h1, hp1, hp2, hp3] using hb
            exact List.any_eq_true.mp hchk |>.imp fun e he ↦
              ⟨he.1, of_decide_eq_true he.2⟩
        obtain ⟨e, heE, he1, he2, hc1, hc2⟩ := hstep
        refine mem_bigSemigroup_iff.mpr (Or.inr ⟨![e.1, e.2],
          (mem_E13_iff _).mpr (by simpa [e13Pairs] using heE),
          ![x 0 - e.1, x 1 - e.2], (mem_intCone_E13_iff _).mpr ⟨hc1, hc2⟩, ?_⟩)
        ext i; fin_cases i <;> simp <;> omega

/-- `E13` is finite. -/
theorem finite_E13 : E13.Finite := by
  have hsub : E13 ⊆ (fun p : ℕ × ℕ ↦ ![p.1, p.2]) '' (e13Pairs.toFinset : Set (ℕ × ℕ)) := by
    intro x hx
    refine ⟨(x 0, x 1), List.mem_toFinset.mpr hx, by ext i; fin_cases i <;> rfl⟩
  exact ((e13Pairs.toFinset).finite_toSet.image _).subset hsub

/-- `E13` is $\mathcal{C}(E_{13})$-incomparable. -/
theorem isIncomparable_E13 : IsIncomparable E13 := by
  refine isIncomparable_iff.mpr ⟨finite_E13, fun e he h0 ↦ ?_, fun e₁ he₁ e₂ he₂ hle ↦ ?_⟩
  · have : ∀ p ∈ e13Pairs, p ≠ (0, 0) := by decide
    exact this (e 0, e 1) he (Prod.ext (congrFun h0 0) (congrFun h0 1))
  · obtain ⟨c, hc, hsum⟩ := leMonoid_iff.mp hle
    rw [mem_intCone_E13_iff] at hc
    have hc1 : e₁ 0 + c 0 = e₂ 0 := by simpa using congrFun hsum 0
    have hc2 : e₁ 1 + c 1 = e₂ 1 := by simpa using congrFun hsum 1
    have hchk : ∀ p₁ ∈ e13Pairs, ∀ p₂ ∈ e13Pairs, p₁.1 ≤ p₂.1 → p₁.2 ≤ p₂.2 →
        3 * (p₂.2 - p₁.2) ≤ 2 * (p₂.1 - p₁.1) → p₂.1 - p₁.1 ≤ 7 * (p₂.2 - p₁.2) →
        p₁ = p₂ := by decide
    have hpeq := hchk (e₁ 0, e₁ 1) he₁ (e₂ 0, e₂ 1) he₂ (by omega) (by omega)
      (by omega) (by omega)
    ext i; fin_cases i <;> [exact congrArg Prod.fst hpeq; exact congrArg Prod.snd hpeq]

/-- The gap set of `bigSemigroup E13` is precisely `{(3, 1), (3, 2), (6, 1)}` (`RE.pdf`). -/
theorem gaps_bigSemigroup_E13 :
    gaps (bigSemigroup E13) = {![3, 1], ![3, 2], ![6, 1]} := by
  rw [gaps_def, intCone_bigSemigroup]
  ext x
  simp only [Set.mem_sdiff, SetLike.mem_coe, mem_intCone_E13_iff, mem_bigSemigroup_E13_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨h0, h1⟩, hnot⟩
    by_contra hnone
    push Not at hnone
    exact hnot (Or.inr ⟨h0, h1, hnone.1, hnone.2.1, hnone.2.2⟩)
  · rintro (rfl | rfl | rfl)
    · refine ⟨by decide, fun h ↦ ?_⟩
      rcases h with h0 | ⟨_, _, hne, _⟩
      · have := congrFun h0 0; simp at this
      · exact hne rfl
    · refine ⟨by decide, fun h ↦ ?_⟩
      rcases h with h0 | ⟨_, _, _, hne, _⟩
      · have := congrFun h0 0; simp at this
      · exact hne rfl
    · refine ⟨by decide, fun h ↦ ?_⟩
      rcases h with h0 | ⟨_, _, _, _, hne⟩
      · have := congrFun h0 0; simp at this
      · exact hne rfl

/-- The genus of `bigSemigroup E13` is `3`. -/
theorem genus_bigSemigroup_E13 : genus (bigSemigroup E13) = 3 := by
  rw [genus_def, gaps_bigSemigroup_E13]
  have h1 : (![3, 1] : Fin 2 → ℕ) ≠ ![3, 2] := fun h ↦ by have := congrFun h 1; simp at this
  have h2 : (![3, 1] : Fin 2 → ℕ) ≠ ![6, 1] := fun h ↦ by have := congrFun h 0; simp at this
  have h3 : (![3, 2] : Fin 2 → ℕ) ≠ ![6, 1] := fun h ↦ by have := congrFun h 0; simp at this
  rw [Set.ncard_insert_of_notMem (by simp [h1, h2]),
    Set.ncard_insert_of_notMem (by simp [h3]), Set.ncard_singleton]

/-- Example at lines 364–367 (`Strong_arXiv.tex`): applying `rayDeformSemigroup_mem_ST` along the
extremal ray `τ = ℚ ∙₊ ![3, 2]` of `ratCone E13` with `m = 2` and `gtilde = 3` gives a strong
semigroup `T ∈ ST E13` whose carrier is `bigSemigroup E13 \ {(9, 6), (15, 10)}` and whose genus
is `5`. -/
theorem example16_rayDeform_E13 :
    let τ : PointedCone ℚ (Fin 2 → ℚ) := ℚ ∙₊ natToRat 2 ![3, 2]
    ∃ (hτ : (ratCone E13).IsExtremalRay τ) (hn : IsPrimitiveRayGen τ ![3, 2])
      (hgap : ∃ x : Fin 2 → ℕ, natToRat 2 x ∈ τ ∧ x ∉ bigSemigroup E13)
      (hm : minRayMult hτ hn = 2),
      let T := rayDeformSemigroup E13 τ ![3, 2] (minRayMult hτ hn) 3 hτ hn
        (two_le_minRayMult isIncomparable_E13 hτ hn hgap) (minRayMult_nsmul_mem hτ hn) (by omega)
      T ∈ ST E13 ∧ genus T = 5 ∧
        (T : Set (Fin 2 → ℕ)) =
          (bigSemigroup E13 : Set (Fin 2 → ℕ)) \ {![9, 6], ![15, 10]} := by
  let τ : PointedCone ℚ (Fin 2 → ℚ) := ℚ ∙₊ natToRat 2 ![3, 2]
  have hτ_mem : natToRat 2 ![3, 2] ∈ ratCone E13 :=
    mem_intCone_iff_mem_ratCone.mp ((mem_intCone_E13_iff ![3, 2]).mpr (by decide))
  have hrat_x0 : ∀ w ∈ ratCone E13, 0 ≤ w 0 := by
    intro w hw
    rw [ratCone_def] at hw
    induction hw using Submodule.span_induction with
    | mem v hv => obtain ⟨e, _, rfl⟩ := hv; simp
    | zero => simp
    | add _ _ _ _ ha hb => exact add_nonneg ha hb
    | smul c _ _ ha => rw [← Nonneg.coe_smul]; exact mul_nonneg c.2 ha
  have hτ_face : τ.IsFaceOf (ratCone E13) := by
    let φ : Module.Dual ℚ (Fin 2 → ℚ) :=
      { toFun := fun v ↦ 2 * v 0 - 3 * v 1
        map_add' := fun u v ↦ by simp only [Pi.add_apply]; ring
        map_smul' := fun c v ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    have hφ_nn : ∀ z ∈ ratCone E13, 0 ≤ φ z := by
      intro z hz
      rw [ratCone_def] at hz
      induction hz using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨e, he, rfl⟩ := hv
        have hc : ∀ p ∈ e13Pairs, 3 * p.2 ≤ 2 * p.1 := by decide
        have heq : 3 * e 1 ≤ 2 * e 0 := hc (e 0, e 1) he
        have heq' : (3 : ℚ) * (e 1 : ℚ) ≤ (2 : ℚ) * (e 0 : ℚ) := by exact_mod_cast heq
        dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [natToRat_apply]
        linarith
      | zero => simp [φ]
      | add _ _ _ _ ha hb => rw [map_add]; exact add_nonneg ha hb
      | smul c _ _ ha => rw [← Nonneg.coe_smul, map_smul]; exact mul_nonneg c.2 ha
    have hτ_eq : τ = ratCone E13 ⊓ PointedCone.ofSubmodule (LinearMap.ker φ) := by
      ext z
      change z ∈ τ ↔ z ∈ ratCone E13 ∧ z ∈ LinearMap.ker φ
      rw [LinearMap.mem_ker]
      constructor
      · intro hz
        obtain ⟨q, hq0, rfl⟩ := PointedCone.mem_hull_singleton.mp hz
        refine ⟨(ratCone E13).smul_mem hq0 hτ_mem, ?_⟩
        dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
        simp [natToRat_apply]; ring
      · rintro ⟨hzC, hker⟩
        have hker' : 2 * z 0 - 3 * z 1 = 0 := hker
        refine PointedCone.mem_hull_singleton.mpr
          ⟨z 0 / 3, div_nonneg (hrat_x0 z hzC) (by norm_num), ?_⟩
        ext i; fin_cases i <;> simp [natToRat_apply]; linarith
    rw [hτ_eq]
    exact PointedCone.isFaceOf_inf_ker hφ_nn
  have hτ_ne : natToRat 2 ![3, 2] ≠ 0 := fun h ↦ by
    have := congrFun h 0; simp at this
  have hτ : (ratCone E13).IsExtremalRay τ :=
    isExtremalRay_iff.mpr ⟨natToRat 2 ![3, 2], rfl, isExtremalRayGen_iff.mpr ⟨hτ_ne, hτ_face⟩⟩
  have hn : IsPrimitiveRayGen τ ![3, 2] := by
    refine isPrimitiveRayGen_iff.mpr ⟨fun h ↦ by have := congrFun h 0; simp at this,
      fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
    · obtain ⟨q, hq0, hqx⟩ := PointedCone.mem_hull_singleton.mp hx
      have h0 : q * 3 = (x 0 : ℚ) := by simpa [natToRat_apply] using congrFun hqx 0
      have h1 : q * 2 = (x 1 : ℚ) := by simpa [natToRat_apply] using congrFun hqx 1
      have hq_nat : q = ((x 0 - x 1 : ℕ) : ℚ) := by
        have hx01 : (x 1 : ℚ) ≤ (x 0 : ℚ) := by linarith
        have hx01_nat : x 1 ≤ x 0 := by exact_mod_cast hx01
        rw [Nat.cast_sub hx01_nat]
        linarith
      refine ⟨x 0 - x 1, ?_⟩
      ext i; fin_cases i
      · exact Nat.cast_injective (R := ℚ) (by
          change (x 0 : ℚ) = (((x 0 - x 1) • ![3, 2] : Fin 2 → ℕ) 0 : ℕ)
          simp only [Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero, Nat.cast_mul,
            ← hq_nat]
          exact h0.symm)
      · exact Nat.cast_injective (R := ℚ) (by
          change (x 1 : ℚ) = (((x 0 - x 1) • ![3, 2] : Fin 2 → ℕ) 1 : ℕ)
          simp only [Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_one, Nat.cast_mul,
            ← hq_nat]
          exact h1.symm)
    · rintro ⟨k, rfl⟩
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ]
      exact PointedCone.mem_hull_singleton.mpr ⟨k, Nat.cast_nonneg k, rfl⟩
  have hgap : ∃ x : Fin 2 → ℕ, natToRat 2 x ∈ τ ∧ x ∉ bigSemigroup E13 :=
    ⟨![3, 2], PointedCone.subset_hull rfl, fun h ↦ by
      rw [mem_bigSemigroup_E13_iff] at h
      rcases h with h0 | ⟨_, _, _, hne, _⟩
      · have := congrFun h0 0; simp at this
      · exact hne rfl⟩
  have hm : minRayMult hτ hn = 2 := by
    have hge2 := two_le_minRayMult isIncomparable_E13 hτ hn hgap
    have h2mem : 2 • (![3, 2] : Fin 2 → ℕ) ∈ bigSemigroup E13 := by
      rw [show (2 : ℕ) • ![3, 2] = ![6, 4] by decide]
      exact closure_le_bigSemigroup E13
        (AddSubmonoid.subset_closure ((mem_E13_iff _).mpr (by decide)))
    exact le_antisymm (minRayMult_le hτ hn (by decide) h2mem) hge2
  refine ⟨hτ, hn, hgap, hm, ?_⟩
  dsimp only
  obtain ⟨hT_ST, _, hT_gen⟩ := rayDeformSemigroup_mem_ST isIncomparable_E13 hτ hn hgap
    (gtilde := 3) (by rw [hm]; decide)
  refine ⟨hT_ST, by rw [hT_gen, hm, genus_bigSemigroup_E13], ?_⟩
  ext x
  simp only [SetLike.mem_coe, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [mem_rayDeformSemigroup_iff]
  by_cases hxτ : natToRat 2 x ∈ τ
  · obtain ⟨k, rfl⟩ := ((isPrimitiveRayGen_iff.mp hn).2 x).mp hxτ
    simp only [mem_numStrongSemigroup_iff, hm]
    have hnot : ¬ (k • ![3, 2] ∈ bigSemigroup E13 ∧ natToRat 2 (k • ![3, 2]) ∉ τ) :=
      fun ⟨_, h⟩ ↦ h hxτ
    rw [or_iff_right hnot]
    constructor
    · rintro ⟨j, hj, hjk⟩
      have hj_eq : j = k := by
        have := congrArg (fun v : Fin 2 → ℕ ↦ v 0) hjk
        simp only [Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero] at this
        omega
      subst hj_eq
      refine ⟨(mem_bigSemigroup_ray_iff isIncomparable_E13 hτ hn j).mpr ?_, ?_⟩
      · rcases hj with ⟨t, _, rfl⟩ | hk7
        · by_cases ht0 : t = 0
          · left; simp [ht0]
          · right; omega
        · right; omega
      · rintro (heq | heq)
        · have hsum := congrArg (fun v : Fin 2 → ℕ ↦ v 0) heq
          simp only [Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero] at hsum
          rcases hj with ⟨t, _, hk2⟩ | hk7 <;> omega
        · have hsum := congrArg (fun v : Fin 2 → ℕ ↦ v 0) heq
          simp only [Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero] at hsum
          rcases hj with ⟨t, _, hk2⟩ | hk7 <;> omega
    · rintro ⟨hkR, hne⟩
      have hk_cases := (mem_bigSemigroup_ray_iff isIncomparable_E13 hτ hn k).mp hkR
      rw [hm] at hk_cases
      refine ⟨k, ?_, rfl⟩
      rcases hk_cases with rfl | hk2
      · exact Or.inl ⟨0, by decide, by decide⟩
      · by_cases hk7 : 7 ≤ k
        · exact Or.inr (by omega)
        · have : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl
          · exact Or.inl ⟨1, by decide, by decide⟩
          · exfalso; exact hne (Or.inl (by decide))
          · exact Or.inl ⟨2, by decide, by decide⟩
          · exfalso; exact hne (Or.inr (by decide))
          · exact Or.inl ⟨3, by decide, by decide⟩
  · constructor
    · rintro (⟨hxR, _⟩ | ⟨k, _, rfl⟩)
      · refine ⟨hxR, fun hor ↦ hxτ (by
          rcases hor with rfl | rfl
          · rw [show (![9, 6] : Fin 2 → ℕ) = 3 • ![3, 2] by decide, map_nsmul,
              ← Nat.cast_smul_eq_nsmul ℚ]
            exact PointedCone.mem_hull_singleton.mpr ⟨3, by norm_num, rfl⟩
          · rw [show (![15, 10] : Fin 2 → ℕ) = 5 • ![3, 2] by decide, map_nsmul,
              ← Nat.cast_smul_eq_nsmul ℚ]
            exact PointedCone.mem_hull_singleton.mpr ⟨5, by norm_num, rfl⟩)⟩
      · exact (hxτ (((isPrimitiveRayGen_iff.mp hn).2 (k • ![3, 2])).mpr ⟨k, rfl⟩)).elim
    · exact fun ⟨hxR, _⟩ ↦ Or.inl ⟨hxR, hxτ⟩

end Papers.arxiv_2606_28420

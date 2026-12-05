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
# Example at Lines 401–405 & Erratum #2 (`L385`, `L401–405`)

Formalizes the Section 5 example (`Strong_arXiv.tex`, lines 401–405) illustrating Proposition
`\ref{AconLineaMinimal}`, together with the Erratum #2 comparison between `gtilde = 2` and
`gtilde = 3`:

- For `E17 = {(3,1), (3,2), (4,1), (4,2), (5,1), (6,1), (7,1)}`, `bigSemigroup E17` has single
  gap `![2, 1]` (`genus = 1`), `extraGensSet (bigSemigroup E17) = {![5, 2], ![5, 3]}`, and
  `upsilonProj P ![5, 3] = ![1]` generates `specialLineSubmonoid`. Applying
  `prop_lineDeformSemigroup` with `a = ![5, 3]` gives `T₂ ∈ ST E17` of genus `4` and extra
  generators `{![5, 2], ![14, 9]}` (`gtilde = 2`), whereas `gtilde = 3` (four removed elements as
  printed at line 404) yields `genus T₃ = 5 ≠ 4` (`erratum2_prop385_and_example404`), and the
  printed `a = ![3, 2]` lies in `E17` rather than `extraGensSet (bigSemigroup E17)`.

## Source correspondence

- `Strong_arXiv.tex`, Section 5 (lines 380–386, 401–405).

## Formalization Notes

- Verified Lean counterexample (`erratum2_prop385_and_example404`) for Erratum #2 (genus off-by-one
  at line 385 and `gtilde = 2` vs `gtilde = 3` and `a = (3, 2)` vs `a = (5, 3)` at line 404).
-/

public section

namespace Papers.arxiv_2606_28420

open Algebra Function PointedCone

private def e17Pairs : List (ℕ × ℕ) :=
  [(3, 1), (3, 2), (4, 1), (4, 2), (5, 1), (6, 1), (7, 1)]

/-- Multiplicity set `E17 = {(3,1), (3,2), (4,1), (4,2), (5,1), (6,1), (7,1)}` of Example at
lines 401–405 (`Strong_arXiv.tex`). -/
def E17 : Set (Fin 2 → ℕ) := {x | (x 0, x 1) ∈ e17Pairs}

theorem mem_E17_iff (x : Fin 2 → ℕ) :
    x ∈ E17 ↔ (x 0, x 1) ∈ [(3, 1), (3, 2), (4, 1), (4, 2), (5, 1), (6, 1), (7, 1)] := by
  rw [E17, e17Pairs]; rfl

/-- Finiteness of `E17`. -/
theorem finite_E17 : E17.Finite := by
  have hsub : E17 ⊆ (fun p : ℕ × ℕ ↦ ![p.1, p.2]) '' (e17Pairs.toFinset : Set (ℕ × ℕ)) :=
    fun x hx ↦ ⟨(x 0, x 1), List.mem_toFinset.mpr hx, by ext i; fin_cases i <;> rfl⟩
  exact ((e17Pairs.toFinset).finite_toSet.image _).subset hsub

/-- Integer-cone membership characterization for `E17`. -/
theorem mem_intCone_E17_iff (x : Fin 2 → ℕ) :
    x ∈ intCone E17 ↔ 3 * x 1 ≤ 2 * x 0 ∧ x 0 ≤ 7 * x 1 := by
  have hiff := mem_intCone_twoRay_iff (r₀ := ![7, 1]) (r₁ := ![3, 2])
    (a₀ := 3) (b₀ := 2) (a₁ := 1) (b₁ := 7) (D := 11)
    ((mem_E17_iff _).mpr (by decide)) ((mem_E17_iff _).mpr (by decide)) (by decide)
    (fun e he ↦ by
      rw [mem_E17_iff] at he
      have : ∀ p ∈ [(3, 1), (3, 2), (4, 1), (4, 2), (5, 1), (6, 1), (7, 1)],
          3 * p.2 ≤ 2 * p.1 ∧ 1 * p.1 ≤ 7 * p.2 := by decide
      exact this (e 0, e 1) he)
    (fun y h0 h1 ↦ by ext i; fin_cases i <;> simp <;> omega) x
  simpa only [one_mul] using hiff

private def isR17Bool (p : ℕ × ℕ) : Bool :=
  (p == (0, 0)) || (decide (3 * p.2 ≤ 2 * p.1 ∧ p.1 ≤ 7 * p.2) && !(p == (2, 1)))

/-- Explicit membership characterization for `bigSemigroup E17`. -/
theorem mem_bigSemigroup_E17_iff (x : Fin 2 → ℕ) :
    x ∈ bigSemigroup E17 ↔
      x = 0 ∨ (3 * x 1 ≤ 2 * x 0 ∧ x 0 ≤ 7 * x 1 ∧ x ≠ ![2, 1]) := by
  constructor
  · intro hx
    rcases mem_bigSemigroup_iff.mp hx with rfl | ⟨e, he, c, hc, rfl⟩
    · exact Or.inl rfl
    · rw [mem_intCone_E17_iff] at hc; rw [mem_E17_iff] at he; right
      have he_cone : 3 * e 1 ≤ 2 * e 0 ∧ e 0 ≤ 7 * e 1 := by
        have : ∀ p ∈ e17Pairs, 3 * p.2 ≤ 2 * p.1 ∧ p.1 ≤ 7 * p.2 := by decide
        exact this (e 0, e 1) he
      refine ⟨by simp; omega, by simp; omega, fun hbad ↦ ?_⟩
      have h0 : e 0 + c 0 = 2 := by simpa using congrFun hbad 0
      have : ∀ p ∈ e17Pairs, 3 ≤ p.1 := by decide
      have he3 := this (e 0, e 1) he
      omega
  · rintro (rfl | ⟨h1, h2, hne⟩)
    · exact (bigSemigroup E17).zero_mem
    · by_cases hx0 : x = 0
      · subst hx0; exact (bigSemigroup E17).zero_mem
      · have hstep : ∃ e ∈ e17Pairs, e.1 ≤ x 0 ∧ e.2 ≤ x 1 ∧
            3 * (x 1 - e.2) ≤ 2 * (x 0 - e.1) ∧ x 0 - e.1 ≤ 7 * (x 1 - e.2) := by
          by_cases hbig : 14 ≤ x 0 + x 1
          · by_cases h32 : 3 ≤ x 0 ∧ 2 ≤ x 1 ∧
                3 * (x 1 - 2) ≤ 2 * (x 0 - 3) ∧ x 0 - 3 ≤ 7 * (x 1 - 2)
            · exact ⟨(3, 2), by decide, h32.1, h32.2.1, h32.2.2.1, h32.2.2.2⟩
            · by_cases h71 : 7 ≤ x 0 ∧ 1 ≤ x 1 ∧
                  3 * (x 1 - 1) ≤ 2 * (x 0 - 7) ∧ x 0 - 7 ≤ 7 * (x 1 - 1)
              · exact ⟨(7, 1), by decide, h71.1, h71.2.1, h71.2.2.1, h71.2.2.2⟩
              · exact ⟨(3, 1), by decide, by omega, by omega, by omega, by omega⟩
          · have hbox : ∀ a ≤ 13, ∀ b ≤ 13,
                (!(!(a == 0 && b == 0) && 3 * b ≤ 2 * a && a ≤ 7 * b && (a, b) ≠ (2, 1)) ||
                  e17Pairs.any (fun e ↦ decide (e.1 ≤ a ∧ e.2 ≤ b ∧
                    3 * (b - e.2) ≤ 2 * (a - e.1) ∧ a - e.1 ≤ 7 * (b - e.2)))) = true := by
              decide
            have hb := hbox (x 0) (by omega) (x 1) (by omega)
            have hx_nz : (x 0 == 0 && x 1 == 0) = false := by
              by_cases hxa : x 0 = 0
              · have hxb : x 1 ≠ 0 := fun h ↦ hx0 (by ext i; fin_cases i <;> simp [hxa, h])
                simp [hxa, hxb]
              · simp [hxa]
            have hp21 : (x 0, x 1) ≠ (2, 1) := fun h ↦
              hne (by ext i; fin_cases i <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h])
            have hchk : e17Pairs.any (fun e ↦ decide (e.1 ≤ x 0 ∧ e.2 ≤ x 1 ∧
                3 * (x 1 - e.2) ≤ 2 * (x 0 - e.1) ∧ x 0 - e.1 ≤ 7 * (x 1 - e.2))) = true := by
              simpa [hx_nz, h1, h2, hp21] using hb
            exact List.any_eq_true.mp hchk |>.imp fun e he ↦ ⟨he.1, of_decide_eq_true he.2⟩
        obtain ⟨e, heE, _, _, hc1, hc2⟩ := hstep
        refine mem_bigSemigroup_iff.mpr (Or.inr ⟨![e.1, e.2],
          (mem_E17_iff _).mpr (by simpa [e17Pairs] using heE),
          ![x 0 - e.1, x 1 - e.2], (mem_intCone_E17_iff _).mpr ⟨hc1, hc2⟩, ?_⟩)
        ext i; fin_cases i <;> simp <;> omega

private lemma isR17Bool_eq_true_iff (x : Fin 2 → ℕ) :
    isR17Bool (x 0, x 1) = true ↔ x ∈ bigSemigroup E17 := by
  rw [mem_bigSemigroup_E17_iff]
  simp only [isR17Bool, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    beq_eq_false_iff_ne, decide_eq_true_eq, Prod.ext_iff]
  constructor
  · rintro (h0 | ⟨⟨h1, h2⟩, hne⟩)
    · left; ext i; fin_cases i <;> [exact h0.1; exact h0.2]
    · right; refine ⟨h1, h2, fun h ↦ hne (Prod.ext (congrFun h 0) (congrFun h 1))⟩
  · rintro (rfl | ⟨h1, h2, hne⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · right; exact ⟨⟨h1, h2⟩, fun h ↦ hne (by
        ext i; fin_cases i <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h])⟩

/-- `E17` is `C(E17)`-incomparable. -/
theorem isIncomparable_E17 : IsIncomparable E17 := by
  refine isIncomparable_iff.mpr ⟨finite_E17, fun e he h0 ↦ ?_, fun e₁ he₁ e₂ he₂ hle ↦ ?_⟩
  · have : ∀ p ∈ e17Pairs, p ≠ (0, 0) := by decide
    exact this (e 0, e 1) he (Prod.ext (congrFun h0 0) (congrFun h0 1))
  · obtain ⟨c, hc, hsum⟩ := leMonoid_iff.mp hle
    rw [mem_intCone_E17_iff] at hc
    have hc1 : e₁ 0 + c 0 = e₂ 0 := by simpa using congrFun hsum 0
    have hc2 : e₁ 1 + c 1 = e₂ 1 := by simpa using congrFun hsum 1
    have hchk : ∀ p₁ ∈ e17Pairs, ∀ p₂ ∈ e17Pairs, p₁.1 ≤ p₂.1 → p₁.2 ≤ p₂.2 →
        3 * (p₂.2 - p₁.2) ≤ 2 * (p₂.1 - p₁.1) → p₂.1 - p₁.1 ≤ 7 * (p₂.2 - p₁.2) →
        p₁ = p₂ := by decide
    have hpeq := hchk (e₁ 0, e₁ 1) he₁ (e₂ 0, e₂ 1) he₂ (by omega) (by omega) (by omega) (by omega)
    ext i; fin_cases i <;> [exact congrArg Prod.fst hpeq; exact congrArg Prod.snd hpeq]

private lemma msg_and_extraGens_T (k : ℕ) (hk : k = 2 ∨ k = 3)
    (T : AddSubmonoid (Fin 2 → ℕ))
    (hT : (T : Set (Fin 2 → ℕ)) =
      {x ∈ bigSemigroup E17 | ¬ ∃ i ≤ k, x = ![5, 3] + i • ![3, 2]}) :
    extraGensSet T =
      if k = 2 then {![5, 2], ![14, 9]} else {![5, 2], ![17, 11]} := by
  classical
  let target : List (ℕ × ℕ) := if k = 2 then [(5, 2), (14, 9)] else [(5, 2), (17, 11)]
  let inTBool : ℕ × ℕ → Bool := fun p ↦
    isR17Bool p && !(2 * p.1 == 3 * p.2 + 1 && decide (p.1 ≤ 5 + 3 * k))
  have hinT : ∀ x : Fin 2 → ℕ, inTBool (x 0, x 1) = true ↔ x ∈ T := by
    intro x
    change inTBool (x 0, x 1) = true ↔ x ∈ (T : Set (Fin 2 → ℕ))
    rw [hT, Set.mem_ofPred_eq]
    simp only [inTBool, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      beq_eq_false_iff_ne, decide_eq_false_iff_not, isR17Bool_eq_true_iff]
    constructor
    · rintro ⟨hxR, hnot⟩
      refine ⟨hxR, fun ⟨i, hi, heq⟩ ↦ ?_⟩
      have h0 : x 0 = 5 + i * 3 := by simpa using congrFun heq 0
      have h1 : x 1 = 3 + i * 2 := by simpa using congrFun heq 1
      rcases hnot with hne | hlt
      · exact hne (by omega)
      · exact hlt (by omega)
    · rintro ⟨hxR, hnot⟩
      refine ⟨hxR, ?_⟩
      by_cases h23 : 2 * x 0 = 3 * x 1 + 1
      · right; intro hxle
        have hx0_ge5 : 5 ≤ x 0 := by
          rcases (mem_bigSemigroup_E17_iff x).mp hxR with rfl | ⟨_, _, hne⟩
          · simp at h23
          · have : x 1 ≠ 0 := fun h ↦ by simp [h] at h23
            have : x 1 ≠ 1 := fun h ↦ hne (by ext i; fin_cases i <;> [simp; exact h]; omega)
            omega
        have hx1_ge3 : 3 ≤ x 1 := by omega
        refine hnot ⟨(x 1 - 3) / 2, by omega, ?_⟩
        have h0_eq : x 0 = 5 + ((x 1 - 3) / 2) * 3 := by omega
        have h1_eq : x 1 = 3 + ((x 1 - 3) / 2) * 2 := by omega
        ext i; fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Matrix.cons_val_zero, smul_eq_mul,
            Pi.smul_apply]
          exact h0_eq
        · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, Matrix.cons_val_one, smul_eq_mul,
            Pi.smul_apply]
          exact h1_eq
      · exact Or.inl h23
  have hmult_T : multSet T = E17 := by
    have hE_sub : E17 ⊆ (T : Set (Fin 2 → ℕ)) := fun e he ↦ by
      rw [hT, Set.mem_ofPred_eq]
      refine ⟨closure_le_bigSemigroup E17 (AddSubmonoid.subset_closure he), fun ⟨i, _, hei⟩ ↦ ?_⟩
      have h23 : ∀ p ∈ e17Pairs, 2 * p.1 ≠ 3 * p.2 + 1 := by decide
      have h0 := congrFun hei 0; have h1 := congrFun hei 1; simp at h0 h1
      exact h23 (e 0, e 1) he (by omega)
    have hT_le : T ≤ bigSemigroup E17 := fun _ hx ↦ (hT ▸ SetLike.mem_coe.mpr hx).1
    have hint : intCone (T : Set (Fin 2 → ℕ)) = intCone E17 :=
      le_antisymm
        (intCone_bigSemigroup (E := E17) ▸ intCone_mono (SetLike.coe_subset_coe.mpr hT_le))
        (intCone_mono hE_sub)
    ext x; rw [mem_multSet_iff, hint]
    refine ⟨fun ⟨hxT, hx0, hmin⟩ ↦ ?_, fun hxE ↦
        ⟨hE_sub hxE, (isIncomparable_iff.mp isIncomparable_E17).2.1 x hxE, fun y hyT hy0 hyx ↦ ?_⟩⟩
    · obtain ⟨e, heE, hex⟩ := exists_mult_le_of_mem (hT_le hxT) hx0
      rw [multSet_bigSemigroup isIncomparable_E17] at heE; rw [intCone_bigSemigroup] at hex
      exact (hmin e (hE_sub heE) ((isIncomparable_iff.mp isIncomparable_E17).2.1 e heE) hex) ▸ heE
    · obtain ⟨e, heE, hey⟩ := exists_mult_le_of_mem (hT_le hyT) hy0
      rw [multSet_bigSemigroup isIncomparable_E17] at heE; rw [intCone_bigSemigroup] at hey
      have := (isIncomparable_iff.mp isIncomparable_E17).2.2 e heE x hxE (leMonoid_trans hey hyx)
      subst this; exact leMonoid_antisymm hyx hey
  have hex_pairs : extraGensSet T = {x : Fin 2 → ℕ | (x 0, x 1) ∈ target} := by
    ext x
    rw [mem_extraGensSet_iff, hmult_T]
    constructor
    · rintro ⟨hx_msg, hx_notE⟩
      have hx_m := mem_msgSet_iff.mp hx_msg
      have hx_inT : inTBool (x 0, x 1) = true := (hinT x).mpr hx_m.1
      have hx_cone : 3 * x 1 ≤ 2 * x 0 ∧ x 0 ≤ 7 * x 1 := by
        have := bigSemigroup_le_intCone E17 (hT ▸ SetLike.mem_coe.mpr hx_m.1).1
        rwa [mem_intCone_E17_iff] at this
      have hsmall : x 0 ≤ 20 ∧ x 1 ≤ 13 := by
        by_contra hbig
        have hex : ∃ e ∈ e17Pairs, e.1 ≤ x 0 ∧ e.2 ≤ x 1 ∧
            inTBool (x 0 - e.1, x 1 - e.2) = true := by
          have hk_le3 : k ≤ 3 := by omega
          by_cases h32 : 3 ≤ x 0 ∧ 2 ≤ x 1 ∧
              3 * (x 1 - 2) ≤ 2 * (x 0 - 3) ∧ x 0 - 3 ≤ 7 * (x 1 - 2) ∧
              ¬ (x 0 - 3 = 2 ∧ x 1 - 2 = 1) ∧
              ¬ (2 * (x 0 - 3) = 3 * (x 1 - 2) + 1 ∧ x 0 - 3 ≤ 5 + 3 * k)
          · refine ⟨(3, 2), by decide, h32.1, h32.2.1, ?_⟩
            simp only [inTBool, isR17Bool, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
              Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not,
              decide_eq_true_eq]
            refine ⟨Or.inr ⟨⟨h32.2.2.1, h32.2.2.2.1⟩, fun h ↦ h32.2.2.2.2.1
              ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩, ?_⟩
            by_cases ha : 2 * (x 0 - 3) = 3 * (x 1 - 2) + 1
            · exact Or.inr (fun hb ↦ h32.2.2.2.2.2 ⟨ha, hb⟩)
            · exact Or.inl ha
          · by_cases h71 : 7 ≤ x 0 ∧ 1 ≤ x 1 ∧
                3 * (x 1 - 1) ≤ 2 * (x 0 - 7) ∧ x 0 - 7 ≤ 7 * (x 1 - 1) ∧
                ¬ (x 0 - 7 = 2 ∧ x 1 - 1 = 1) ∧
                ¬ (2 * (x 0 - 7) = 3 * (x 1 - 1) + 1 ∧ x 0 - 7 ≤ 5 + 3 * k)
            · refine ⟨(7, 1), by decide, h71.1, h71.2.1, ?_⟩
              simp only [inTBool, isR17Bool, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
                Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not,
                decide_eq_true_eq]
              refine ⟨Or.inr ⟨⟨h71.2.2.1, h71.2.2.2.1⟩, fun h ↦ h71.2.2.2.2.1
                ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩, ?_⟩
              by_cases ha : 2 * (x 0 - 7) = 3 * (x 1 - 1) + 1
              · exact Or.inr (fun hb ↦ h71.2.2.2.2.2 ⟨ha, hb⟩)
              · exact Or.inl ha
            · by_cases h41 : 4 ≤ x 0 ∧ 1 ≤ x 1 ∧
                  3 * (x 1 - 1) ≤ 2 * (x 0 - 4) ∧ x 0 - 4 ≤ 7 * (x 1 - 1) ∧
                  ¬ (x 0 - 4 = 2 ∧ x 1 - 1 = 1) ∧
                  ¬ (2 * (x 0 - 4) = 3 * (x 1 - 1) + 1 ∧ x 0 - 4 ≤ 5 + 3 * k)
              · refine ⟨(4, 1), by decide, h41.1, h41.2.1, ?_⟩
                simp only [inTBool, isR17Bool, Bool.and_eq_true, Bool.or_eq_true,
                  Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne,
                  decide_eq_false_iff_not, decide_eq_true_eq]
                refine ⟨Or.inr ⟨⟨h41.2.2.1, h41.2.2.2.1⟩, fun h ↦ h41.2.2.2.2.1
                  ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩, ?_⟩
                by_cases ha : 2 * (x 0 - 4) = 3 * (x 1 - 1) + 1
                · exact Or.inr (fun hb ↦ h41.2.2.2.2.2 ⟨ha, hb⟩)
                · exact Or.inl ha
              · refine ⟨(3, 1), by decide, by omega, by omega, ?_⟩
                simp only [inTBool, isR17Bool, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
                  Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not,
                  decide_eq_true_eq]
                refine ⟨Or.inr ⟨⟨by omega, by omega⟩, fun h ↦ by
                  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; omega⟩, ?_⟩
                exact Or.inl (by omega)
        obtain ⟨e, heE, _, _, hrem⟩ := hex
        have heT : ![e.1, e.2] ∈ T := (hinT _).mp (by
          have : ∀ p ∈ e17Pairs,
              isR17Bool p && !(2 * p.1 == 3 * p.2 + 1 && decide (p.1 ≤ 5 + 3 * k)) = true := by
            rcases hk with rfl | rfl <;> decide
          exact this e heE)
        have he0 : ![e.1, e.2] ≠ 0 := fun h0 ↦ by
          have : ∀ p ∈ e17Pairs, p ≠ (0, 0) := by decide
          exact this e heE (Prod.ext (congrFun h0 0) (congrFun h0 1))
        have hremT : ![x 0 - e.1, x 1 - e.2] ∈ T := (hinT _).mp hrem
        have heq := hx_m.2.2 ![e.1, e.2] heT he0 (leMonoid_iff.mpr ⟨_, hremT, by
          ext i; fin_cases i <;> simp <;> omega⟩)
        have h0 := congrFun heq 0; have h1 := congrFun heq 1
        have hbnd : e.1 ≤ 7 ∧ e.2 ≤ 2 := by
          have : ∀ p ∈ e17Pairs, p.1 ≤ 7 ∧ p.2 ≤ 2 := by decide
          exact this e heE
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        omega
      have hbox : ∀ a ≤ 20, ∀ b ≤ 13,
          (!(inTBool (a, b) && !(a == 0 && b == 0) && !((a, b) ∈ e17Pairs) &&
            !((a, b) ∈ target)) ||
            (e17Pairs ++ target).any (fun e ↦
              decide (e.1 ≤ a ∧ e.2 ≤ b ∧ (e.1 < a ∨ e.2 < b)) &&
                inTBool (a - e.1, b - e.2))) = true := by
        rcases hk with rfl | rfl <;> decide
      have hchk := hbox (x 0) hsmall.1 (x 1) hsmall.2
      have h0 : (x 0 == 0 && x 1 == 0) = false := by
        by_cases hx0 : x 0 = 0
        · have hx1 : x 1 ≠ 0 := fun h ↦ hx_m.2.1 (by ext i; fin_cases i <;> simp [hx0, h])
          simp [hx0, hx1]
        · simp [hx0]
      by_contra hnA
      have h1e : decide ((x 0, x 1) ∈ e17Pairs) = false :=
        decide_eq_false fun h ↦ hx_notE ((mem_E17_iff x).mpr h)
      have h1a : decide ((x 0, x 1) ∈ target) = false := decide_eq_false hnA
      have hchk' : (e17Pairs ++ target).any (fun e ↦
          decide (e.1 ≤ x 0 ∧ e.2 ≤ x 1 ∧ (e.1 < x 0 ∨ e.2 < x 1)) &&
            inTBool (x 0 - e.1, x 1 - e.2)) = true := by
        simpa [hx_inT, h0, h1e, h1a] using hchk
      obtain ⟨g, hg, hcond⟩ := List.any_eq_true.mp hchk'
      rw [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hgT : ![g.1, g.2] ∈ T := (hinT _).mp (by
        have : ∀ p ∈ e17Pairs ++ target, inTBool p = true := by
          rcases hk with rfl | rfl <;> decide
        exact this g hg)
      have hg0 : ![g.1, g.2] ≠ 0 := fun h0' ↦ by
        have : ∀ p ∈ e17Pairs ++ target, p ≠ (0, 0) := by
          rcases hk with rfl | rfl <;> decide
        exact this g hg (Prod.ext (congrFun h0' 0) (congrFun h0' 1))
      have hremT : ![x 0 - g.1, x 1 - g.2] ∈ T := (hinT _).mp hcond.2
      have heq := hx_m.2.2 ![g.1, g.2] hgT hg0 (leMonoid_iff.mpr ⟨_, hremT, by
        ext i; fin_cases i <;> simp <;> omega⟩)
      have hgx0 := congrFun heq 0; have hgx1 := congrFun heq 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hgx0 hgx1
      omega
    · intro hxA
      have hxT : x ∈ T := (hinT x).mp (by
        have : ∀ p ∈ target, inTBool p = true := by
          rcases hk with rfl | rfl <;> decide
        exact this (x 0, x 1) hxA)
      have hx0 : x ≠ 0 := fun h0 ↦ by
        have : ∀ p ∈ target, p ≠ (0, 0) := by
          rcases hk with rfl | rfl <;> decide
        exact this (x 0, x 1) hxA (Prod.ext (congrFun h0 0) (congrFun h0 1))
      have hx_notE : x ∉ E17 := by
        have : ∀ p ∈ target, p ∉ e17Pairs := by
          rcases hk with rfl | rfl <;> decide
        rw [mem_E17_iff]; exact this (x 0, x 1) hxA
      refine ⟨mem_msgSet_of_mem_fin2 x hxT hx0 ?_, hx_notE⟩
      intro a ha b hb habT hab0 habrem
      have hxbnd : x 0 ≤ 17 ∧ x 1 ≤ 11 := by
        have : ∀ p ∈ target, p.1 ≤ 17 ∧ p.2 ≤ 11 := by
          rcases hk with rfl | rfl <;> decide
        exact this (x 0, x 1) hxA
      have hchk_b : ∀ p ∈ target, ∀ a ≤ 17, ∀ b ≤ 11,
          (!(a ≤ p.1 && b ≤ p.2 && inTBool (a, b) && !(a == 0 && b == 0) &&
            inTBool (p.1 - a, p.2 - b)) || (a == p.1 && b == p.2)) = true := by
        rcases hk with rfl | rfl <;> decide
      have hpre_a : inTBool (a, b) = true := (hinT ![a, b]).mpr habT
      have hpre_r : inTBool (x 0 - a, x 1 - b) = true := (hinT ![x 0 - a, x 1 - b]).mpr habrem
      have h00 : (a == 0 && b == 0) = false := by
        by_cases ha0 : a = 0
        · have hb0 : b ≠ 0 := fun hb0 ↦ hab0 (by ext i; fin_cases i <;> simp [ha0, hb0])
          simp [ha0, hb0]
        · simp [ha0]
      have hcb := hchk_b (x 0, x 1) hxA a (by omega) b (by omega)
      simp only at hcb
      rw [decide_eq_true ha, decide_eq_true hb, hpre_a, hpre_r, h00] at hcb
      simp only [Bool.and_true, Bool.not_false, Bool.not_true, Bool.false_or,
        Bool.and_eq_true, beq_iff_eq] at hcb
      ext i; fin_cases i <;> [exact hcb.1; exact hcb.2]
  rw [hex_pairs]
  rcases hk with rfl | rfl
  · simp only [↓reduceIte, target]
    ext x
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h) <;> [left; right] <;>
        (ext i; fin_cases i <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h])
    · rintro (rfl | rfl) <;> decide
  · simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, target]
    ext x
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h) <;> [left; right] <;>
        (ext i; fin_cases i <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h])
    · rintro (rfl | rfl) <;> decide

/-- Example at lines 401–405 & Erratum #2 (`Strong_arXiv.tex`, lines 385, 401–405):
1. `E17` is incomparable, `gaps (bigSemigroup E17) = {![2, 1]}` (`genus = 1`),
   `extraGensSet (bigSemigroup E17) = {![5, 2], ![5, 3]}`, and every extremal ray of `ratCone E17`
   satisfies `τ ∩ ℕ^2 ⊆ bigSemigroup E17`.
2. Taking `τ = ℚ ∙₊ ![3, 2]` and the supporting projection `P` with `forms 0 z = 2 * z 0 - 3 * z 1`,
   `upsilonProj P ![5, 3] = ![1]` generates `specialLineSubmonoid`.
3. With `a = ![5, 3]` and `gtilde = 2` (removing 3 elements `{(5,3), (8,5), (11,7)}`),
   `T₂ ∈ ST E17` has `genus T₂ = 4` and `extraGensSet T₂ = {![5, 2], ![14, 9]}` — matching the
   text's invariant `msg(T) \ E17 = {(5,2), (14,9)}` and genus `4`.
4. With `gtilde = 3` (removing 4 elements `{a, a + n, a + 2n, a + 3n}` as written at line 404),
   `T₃ ∈ ST E17` has `genus T₃ = 5 ≠ 4` and `extraGensSet T₃ = {![5, 2], ![17, 11]}` (Erratum #2),
   while `![3, 2] ∈ E17` and `![3, 2] ∉ extraGensSet (bigSemigroup E17)` (line 404 typo). -/
theorem erratum2_prop385_and_example404 :
    let τ : PointedCone ℚ (Fin 2 → ℚ) := ℚ ∙₊ natToRat 2 ![3, 2]
    IsIncomparable E17 ∧
      gaps (bigSemigroup E17) = {![2, 1]} ∧ genus (bigSemigroup E17) = 1 ∧
      extraGensSet (bigSemigroup E17) = {![5, 2], ![5, 3]} ∧
      ![3, 2] ∈ E17 ∧ ![3, 2] ∉ extraGensSet (bigSemigroup E17) ∧
      ∃ (hrays : ∀ σ ∈ extremalRays E17, ∀ x : Fin 2 → ℕ, natToRat 2 x ∈ σ → x ∈ bigSemigroup E17)
        (hτ : (ratCone E17).IsExtremalRay τ) (P : SupportingRayProjection E17 τ)
        (h53 : ![5, 3] ∈ extraGensSet (bigSemigroup E17))
        (hspec : upsilonProj P ![5, 3] ∈ msgSet (specialLineSubmonoid finite_E17 P)),
        let T₂ := lineDeformSemigroup isIncomparable_E17 hrays hτ P h53 hspec 2
        let T₃ := lineDeformSemigroup isIncomparable_E17 hrays hτ P h53 hspec 3
        (T₂ ∈ ST E17 ∧ genus T₂ = 4 ∧ extraGensSet T₂ = {![5, 2], ![14, 9]}) ∧
          (T₃ ∈ ST E17 ∧ genus T₃ = 5 ∧ extraGensSet T₃ = {![5, 2], ![17, 11]}) := by
  let τ : PointedCone ℚ (Fin 2 → ℚ) := ℚ ∙₊ natToRat 2 ![3, 2]
  have hgaps : gaps (bigSemigroup E17) = {![2, 1]} := by
    rw [gaps_def, intCone_bigSemigroup]
    ext x
    simp only [Set.mem_sdiff, SetLike.mem_coe, mem_intCone_E17_iff, mem_bigSemigroup_E17_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, hnot⟩
      by_contra hne; exact hnot (Or.inr ⟨h1, h2, hne⟩)
    · rintro rfl
      refine ⟨by decide, fun h ↦ ?_⟩
      rcases h with h0 | ⟨_, _, hne⟩
      · have := congrFun h0 0; simp at this
      · exact hne rfl
  have hgenus : genus (bigSemigroup E17) = 1 := by
    rw [genus_def, hgaps, Set.ncard_singleton]
  have hrat_x0 : ∀ w ∈ ratCone E17, 0 ≤ w 0 := by
    intro w hw; rw [ratCone_def] at hw
    induction hw using Submodule.span_induction with
    | mem v hv => obtain ⟨e, _, rfl⟩ := hv; simp
    | zero => simp
    | add _ _ _ _ ha hb => exact add_nonneg ha hb
    | smul c _ _ ha => rw [← Nonneg.coe_smul]; exact mul_nonneg c.2 ha
  have hτ_mem : natToRat 2 ![3, 2] ∈ ratCone E17 :=
    mem_intCone_iff_mem_ratCone.mp ((mem_intCone_E17_iff ![3, 2]).mpr (by decide))
  have hτ_face : τ.IsFaceOf (ratCone E17) := by
    let φ : Module.Dual ℚ (Fin 2 → ℚ) :=
      { toFun := fun v ↦ 2 * v 0 - 3 * v 1
        map_add' := fun u v ↦ by simp only [Pi.add_apply]; ring
        map_smul' := fun c v ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    have hφ_nn : ∀ z ∈ ratCone E17, 0 ≤ φ z := by
      intro z hz; rw [ratCone_def] at hz
      induction hz using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨e, he, rfl⟩ := hv
        have hc : ∀ p ∈ e17Pairs, 3 * p.2 ≤ 2 * p.1 := by decide
        have heq' : (3 : ℚ) * (e 1 : ℚ) ≤ (2 : ℚ) * (e 0 : ℚ) := by
          exact_mod_cast hc (e 0, e 1) he
        dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]; simp only [natToRat_apply]; linarith
      | zero => simp [φ]
      | add _ _ _ _ ha hb => rw [map_add]; exact add_nonneg ha hb
      | smul c _ _ ha => rw [← Nonneg.coe_smul, map_smul]; exact mul_nonneg c.2 ha
    have hτ_eq : τ = ratCone E17 ⊓ PointedCone.ofSubmodule (LinearMap.ker φ) := by
      ext z; change z ∈ τ ↔ z ∈ ratCone E17 ∧ z ∈ LinearMap.ker φ
      rw [LinearMap.mem_ker]; constructor
      · intro hz; obtain ⟨q, hq0, rfl⟩ := PointedCone.mem_hull_singleton.mp hz
        refine ⟨(ratCone E17).smul_mem hq0 hτ_mem, ?_⟩
        dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]; simp [natToRat_apply]; ring
      · rintro ⟨hzC, hker⟩
        have hker' : 2 * z 0 - 3 * z 1 = 0 := hker
        refine PointedCone.mem_hull_singleton.mpr
          ⟨z 0 / 3, div_nonneg (hrat_x0 z hzC) (by norm_num), ?_⟩
        ext i; fin_cases i <;> simp [natToRat_apply]; linarith
    rw [hτ_eq]; exact PointedCone.isFaceOf_inf_ker hφ_nn
  have hτ : (ratCone E17).IsExtremalRay τ := isExtremalRay_iff.mpr
    ⟨natToRat 2 ![3, 2], rfl, isExtremalRayGen_iff.mpr
      ⟨fun h ↦ by have := congrFun h 0; simp at this, hτ_face⟩⟩
  have hrayGen32 : rayGen E17 τ = ![3, 2] := by
    have hn : IsPrimitiveRayGen τ ![3, 2] := by
      refine isPrimitiveRayGen_iff.mpr ⟨fun h ↦ by have := congrFun h 0; simp at this,
        fun x ↦ ⟨fun hx ↦ ?_, fun ⟨k, hkx⟩ ↦ ?_⟩⟩
      · obtain ⟨q, hq0, hqx⟩ := PointedCone.mem_hull_singleton.mp hx
        have h0 : q * 3 = (x 0 : ℚ) := by simpa [natToRat_apply] using congrFun hqx 0
        have h1 : q * 2 = (x 1 : ℚ) := by simpa [natToRat_apply] using congrFun hqx 1
        have hx01 : x 1 ≤ x 0 := by exact_mod_cast (by linarith : (x 1 : ℚ) ≤ (x 0 : ℚ))
        have hq_nat : q = ((x 0 - x 1 : ℕ) : ℚ) := by rw [Nat.cast_sub hx01]; linarith
        refine ⟨x 0 - x 1, ?_⟩
        ext i; fin_cases i
        · exact Nat.cast_injective (R := ℚ) (by
            change (x 0 : ℚ) = (((x 0 - x 1) • ![3, 2] : Fin 2 → ℕ) 0 : ℕ)
            simp only [Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero, Nat.cast_mul,
              ← hq_nat]; exact h0.symm)
        · exact Nat.cast_injective (R := ℚ) (by
            change (x 1 : ℚ) = (((x 0 - x 1) • ![3, 2] : Fin 2 → ℕ) 1 : ℕ)
            simp only [Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_one, Nat.cast_mul,
              ← hq_nat]; exact h1.symm)
      · rw [hkx, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ]
        exact PointedCone.mem_hull_singleton.mpr ⟨k, Nat.cast_nonneg k, rfl⟩
    exact isPrimitiveRayGen_unique (isPrimitiveRayGen_rayGen hτ) hn
  have hrays :
      ∀ σ ∈ extremalRays E17, ∀ x : Fin 2 → ℕ, natToRat 2 x ∈ σ → x ∈ bigSemigroup E17 := by
    intro σ hσ x hxσ
    have hσ_ext := mem_extremalRays_iff.mp hσ
    obtain ⟨v, hσeq, _⟩ := isExtremalRay_iff.mp hσ_ext
    by_cases hx0 : x = 0
    · subst hx0; exact (bigSemigroup E17).zero_mem
    · have hxrat : natToRat 2 x ∈ ratCone E17 := hσ_ext.isFaceOf.le hxσ
      have hcone := (mem_intCone_E17_iff x).mp (mem_intCone_iff_mem_ratCone.mpr hxrat)
      refine (mem_bigSemigroup_E17_iff x).mpr (Or.inr ⟨hcone.1, hcone.2, fun hx21 ↦ ?_⟩)
      have h71_rat : natToRat 2 ![7, 1] ∈ ratCone E17 :=
        subset_ratCone_image E17 ⟨![7, 1], (mem_E17_iff _).mpr (by decide), rfl⟩
      have h532_rat : (5 : ℚ) • natToRat 2 ![3, 2] ∈ ratCone E17 :=
        (ratCone E17).smul_mem (by norm_num) hτ_mem
      have h21_eq : natToRat 2 ![7, 1] + (5 : ℚ) • natToRat 2 ![3, 2] =
          (11 : ℚ) • natToRat 2 ![2, 1] := by
        ext i; fin_cases i <;> simp [natToRat_apply] <;> norm_num
      have h21_mem : (11 : ℚ) • natToRat 2 ![2, 1] ∈ σ :=
        σ.smul_mem (by norm_num) (hx21 ▸ hxσ)
      have h71_σ : natToRat 2 ![7, 1] ∈ σ :=
        hσ_ext.isFaceOf.mem_of_add_mem_left h71_rat h532_rat (h21_eq.symm ▸ h21_mem)
      have h532_σ : (5 : ℚ) • natToRat 2 ![3, 2] ∈ σ :=
        hσ_ext.isFaceOf.mem_of_add_mem_right h71_rat h532_rat (h21_eq.symm ▸ h21_mem)
      rw [hσeq] at h71_σ h532_σ
      obtain ⟨q₁, _, hq₁⟩ := PointedCone.mem_hull_singleton.mp h71_σ
      obtain ⟨q₂, _, hq₂⟩ := PointedCone.mem_hull_singleton.mp h532_σ
      have ha0 := congrFun hq₁ 0; have ha1 := congrFun hq₁ 1
      have hb0 := congrFun hq₂ 0; have hb1 := congrFun hq₂ 1
      simp only [Pi.smul_apply, smul_eq_mul, natToRat_apply] at ha0 ha1 hb0 hb1
      have : (q₁ * v 0) * (q₂ * v 1) = (q₂ * v 0) * (q₁ * v 1) := by ring
      rw [ha0, ha1, hb0, hb1] at this
      norm_num at this
  let form0 : (Fin 2 → ℤ) →+ ℤ :=
    { toFun := fun z ↦ 2 * z 0 - 3 * z 1
      map_zero' := by simp
      map_add' := fun x y ↦ by simp only [Pi.add_apply]; ring }
  let P : SupportingRayProjection E17 τ :=
    { forms := fun _ ↦ form0
      nonneg_on_intCone := fun z hz _ ↦ by
        rw [mem_intCone_E17_iff] at hz
        dsimp only [form0, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; simp; omega
      ker_iff := fun z ↦ by
        simp only [Fin.isValue, form0, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          hrayGen32, Submodule.mem_span_singleton]
        constructor
        · intro hz
          refine ⟨(z 0 : ℚ) / 3, ?_⟩
          have hz0 : 2 * z 0 - 3 * z 1 = 0 := hz 0
          have hzQ : (2 : ℚ) * (z 0 : ℚ) = 3 * (z 1 : ℚ) := by
            exact_mod_cast (by omega : 2 * z 0 = 3 * z 1)
          ext i; fin_cases i <;> simp [natToRat_apply]
          linarith
        · rintro ⟨q, hqz⟩
          have h0 := congrFun hqz 0; have h1 := congrFun hqz 1
          simp only [Pi.smul_apply, smul_eq_mul, natToRat_apply] at h0 h1
          have hzQ : (2 : ℚ) * (z 0 : ℚ) - 3 * (z 1 : ℚ) = 0 := by rw [← h0, ← h1]; simp; ring
          intro _; exact_mod_cast hzQ }
  have hextraR : extraGensSet (bigSemigroup E17) = {![5, 2], ![5, 3]} := by
    have h52_mem : ![5, 2] ∈ bigSemigroup E17 := (mem_bigSemigroup_E17_iff _).mpr
      (Or.inr ⟨by decide, by decide, fun h ↦ by have := congrFun h 0; simp at this⟩)
    have h53_mem : ![5, 3] ∈ bigSemigroup E17 := (mem_bigSemigroup_E17_iff _).mpr
      (Or.inr ⟨by decide, by decide, fun h ↦ by have := congrFun h 0; simp at this⟩)
    have hcheck_min : ∀ p ∈ [(5, 2), (5, 3)], ∀ a ≤ 5, ∀ b ≤ 3,
        (!(a ≤ p.1 && b ≤ p.2 && isR17Bool (a, b) && !(a == 0 && b == 0) &&
          isR17Bool (p.1 - a, p.2 - b)) || (a == p.1 && b == p.2)) = true := by
      decide
    have h52_msg : ![5, 2] ∈ msgSet (bigSemigroup E17) := by
      refine mem_msgSet_of_mem_fin2 ![5, 2] h52_mem
        (fun h ↦ by have := congrFun h 0; simp at this) ?_
      intro a ha b hb habR hab0 habrem
      have ha' : a ≤ 5 := by simpa using ha
      have hb' : b ≤ 2 := by simpa using hb
      have h00 : (a == 0 && b == 0) = false := by
        by_cases ha0 : a = 0
        · have hb0 : b ≠ 0 := fun hb0 ↦ hab0 (by ext i; fin_cases i <;> simp [ha0, hb0])
          simp [ha0, hb0]
        · simp [ha0]
      have hcb := hcheck_min (5, 2) (by decide) a ha' b (by omega)
      have hpre_a : isR17Bool (a, b) = true := by
        simpa using (isR17Bool_eq_true_iff ![a, b]).mpr habR
      have hpre_r : isR17Bool (5 - a, 2 - b) = true := by
        simpa using (isR17Bool_eq_true_iff ![5 - a, 2 - b]).mpr habrem
      simp only [decide_eq_true ha', decide_eq_true hb', hpre_a, hpre_r, h00,
        Bool.and_true, Bool.not_false, Bool.not_true, Bool.false_or,
        Bool.and_eq_true, beq_iff_eq] at hcb
      ext i; fin_cases i <;> [exact hcb.1; exact hcb.2]
    have h53_msg : ![5, 3] ∈ msgSet (bigSemigroup E17) := by
      refine mem_msgSet_of_mem_fin2 ![5, 3] h53_mem
        (fun h ↦ by have := congrFun h 0; simp at this) ?_
      intro a ha b hb habR hab0 habrem
      have ha' : a ≤ 5 := by simpa using ha
      have hb' : b ≤ 3 := by simpa using hb
      have h00 : (a == 0 && b == 0) = false := by
        by_cases ha0 : a = 0
        · have hb0 : b ≠ 0 := fun hb0 ↦ hab0 (by ext i; fin_cases i <;> simp [ha0, hb0])
          simp [ha0, hb0]
        · simp [ha0]
      have hcb := hcheck_min (5, 3) (by decide) a ha' b hb'
      have hpre_a : isR17Bool (a, b) = true := by
        simpa using (isR17Bool_eq_true_iff ![a, b]).mpr habR
      have hpre_r : isR17Bool (5 - a, 3 - b) = true := by
        simpa using (isR17Bool_eq_true_iff ![5 - a, 3 - b]).mpr habrem
      simp only [decide_eq_true ha', decide_eq_true hb', hpre_a, hpre_r, h00,
        Bool.and_true, Bool.not_false, Bool.not_true, Bool.false_or,
        Bool.and_eq_true, beq_iff_eq] at hcb
      ext i; fin_cases i <;> [exact hcb.1; exact hcb.2]
    have hmultR : multSet (bigSemigroup E17) = E17 := multSet_bigSemigroup isIncomparable_E17
    ext x
    rw [mem_extraGensSet_iff, hmultR, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx_msg, hx_notE⟩
      have hx_m := mem_msgSet_iff.mp hx_msg
      have hx_cone := (mem_intCone_E17_iff x).mp (bigSemigroup_le_intCone E17 hx_m.1)
      have hsmall : x 0 ≤ 7 ∧ x 1 ≤ 3 := by
        by_contra hbig
        have hex : ∃ e ∈ e17Pairs, e.1 ≤ x 0 ∧ e.2 ≤ x 1 ∧
            isR17Bool (x 0 - e.1, x 1 - e.2) = true := by
          by_cases h32 : 3 ≤ x 0 ∧ 2 ≤ x 1 ∧
              3 * (x 1 - 2) ≤ 2 * (x 0 - 3) ∧ x 0 - 3 ≤ 7 * (x 1 - 2) ∧
              ¬ (x 0 - 3 = 2 ∧ x 1 - 2 = 1)
          · refine ⟨(3, 2), by decide, h32.1, h32.2.1, ?_⟩
            simp only [isR17Bool, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
              beq_eq_false_iff_ne, decide_eq_true_eq]
            exact Or.inr ⟨⟨h32.2.2.1, h32.2.2.2.1⟩, fun h ↦ h32.2.2.2.2
              ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
          · by_cases h71 : 7 ≤ x 0 ∧ 1 ≤ x 1 ∧
                3 * (x 1 - 1) ≤ 2 * (x 0 - 7) ∧ x 0 - 7 ≤ 7 * (x 1 - 1) ∧
                ¬ (x 0 - 7 = 2 ∧ x 1 - 1 = 1)
            · refine ⟨(7, 1), by decide, h71.1, h71.2.1, ?_⟩
              simp only [isR17Bool, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
                beq_eq_false_iff_ne, decide_eq_true_eq]
              exact Or.inr ⟨⟨h71.2.2.1, h71.2.2.2.1⟩, fun h ↦ h71.2.2.2.2
                ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
            · refine ⟨(3, 1), by decide, by omega, by omega, ?_⟩
              simp only [isR17Bool, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
                beq_eq_false_iff_ne, decide_eq_true_eq]
              exact Or.inr ⟨⟨by omega, by omega⟩, fun h ↦ by
                have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; omega⟩
        obtain ⟨e, heE, _, _, hrem⟩ := hex
        have heR : ![e.1, e.2] ∈ bigSemigroup E17 := closure_le_bigSemigroup E17
          (AddSubmonoid.subset_closure ((mem_E17_iff _).mpr (by simpa [e17Pairs] using heE)))
        have he0 : ![e.1, e.2] ≠ 0 := fun h0 ↦ by
          have : ∀ p ∈ e17Pairs, p ≠ (0, 0) := by decide
          exact this e heE (Prod.ext (congrFun h0 0) (congrFun h0 1))
        have hremR : ![x 0 - e.1, x 1 - e.2] ∈ bigSemigroup E17 :=
          (isR17Bool_eq_true_iff _).mp hrem
        have heq := hx_m.2.2 ![e.1, e.2] heR he0 (leMonoid_iff.mpr ⟨_, hremR, by
          ext i; fin_cases i <;> simp <;> omega⟩)
        have h0 := congrFun heq 0; have h1 := congrFun heq 1
        have hbnd : e.1 ≤ 7 ∧ e.2 ≤ 2 := by
          have : ∀ p ∈ e17Pairs, p.1 ≤ 7 ∧ p.2 ≤ 2 := by decide
          exact this e heE
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        omega
      let a17 : List (ℕ × ℕ) := [(5, 2), (5, 3)]
      have hbox : ∀ a ≤ 7, ∀ b ≤ 3,
          (!(isR17Bool (a, b) && !(a == 0 && b == 0) &&
            !((a, b) ∈ e17Pairs) && !((a, b) ∈ a17)) ||
            e17Pairs.any (fun e ↦
              decide (e.1 ≤ a ∧ e.2 ≤ b ∧ (e.1 < a ∨ e.2 < b)) &&
                isR17Bool (a - e.1, b - e.2))) = true := by
        decide
      have hchk := hbox (x 0) hsmall.1 (x 1) hsmall.2
      have hR := (isR17Bool_eq_true_iff x).mpr hx_m.1
      have h0 : (x 0 == 0 && x 1 == 0) = false := by
        by_cases hx0 : x 0 = 0
        · have hx1 : x 1 ≠ 0 := fun h ↦ hx_m.2.1 (by ext i; fin_cases i <;> simp [hx0, h])
          simp [hx0, hx1]
        · simp [hx0]
      by_contra hnA
      have hnA' : (x 0, x 1) ∉ a17 := fun h ↦ by
        rcases (by simpa [a17] using h : (x 0, x 1) = (5, 2) ∨ (x 0, x 1) = (5, 3)) with h' | h'
        · exact hnA (Or.inl (by
            ext i; fin_cases i <;> [exact congrArg Prod.fst h'; exact congrArg Prod.snd h']))
        · exact hnA (Or.inr (by
            ext i; fin_cases i <;> [exact congrArg Prod.fst h'; exact congrArg Prod.snd h']))
      have h1e : decide ((x 0, x 1) ∈ e17Pairs) = false :=
        decide_eq_false fun h ↦ hx_notE ((mem_E17_iff x).mpr h)
      have h1a : decide ((x 0, x 1) ∈ a17) = false := decide_eq_false hnA'
      have hchk' : e17Pairs.any (fun e ↦
          decide (e.1 ≤ x 0 ∧ e.2 ≤ x 1 ∧ (e.1 < x 0 ∨ e.2 < x 1)) &&
            isR17Bool (x 0 - e.1, x 1 - e.2)) = true := by
        simpa [hR, h0, h1e, h1a] using hchk
      obtain ⟨g, hg, hcond⟩ := List.any_eq_true.mp hchk'
      rw [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hgR : ![g.1, g.2] ∈ bigSemigroup E17 := (isR17Bool_eq_true_iff _).mp (by
        have : ∀ p ∈ e17Pairs, isR17Bool p = true := by decide
        exact this g hg)
      have hg0 : ![g.1, g.2] ≠ 0 := fun h0' ↦ by
        have : ∀ p ∈ e17Pairs, p ≠ (0, 0) := by decide
        exact this g hg (Prod.ext (congrFun h0' 0) (congrFun h0' 1))
      have hremR : ![x 0 - g.1, x 1 - g.2] ∈ bigSemigroup E17 :=
        (isR17Bool_eq_true_iff _).mp hcond.2
      have heq := hx_m.2.2 ![g.1, g.2] hgR hg0 (leMonoid_iff.mpr ⟨_, hremR, by
        ext i; fin_cases i <;> simp <;> omega⟩)
      have hgx0 := congrFun heq 0; have hgx1 := congrFun heq 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hgx0 hgx1
      omega
    · rintro (rfl | rfl)
      · exact ⟨h52_msg, fun h ↦ by rw [mem_E17_iff] at h; revert h; decide⟩
      · exact ⟨h53_msg, fun h ↦ by rw [mem_E17_iff] at h; revert h; decide⟩
  have h53 : ![5, 3] ∈ extraGensSet (bigSemigroup E17) := by rw [hextraR]; simp
  have hspec : upsilonProj P ![5, 3] ∈ msgSet (specialLineSubmonoid finite_E17 P) := by
    have hu53 : upsilonProj P ![5, 3] = ![1] := by ext i; fin_cases i; simp [P, form0]
    have h1_mem : (![1] : Fin 1 → ℕ) ∈ specialLineSubmonoid finite_E17 P := by
      rw [← hu53]
      exact upsilonProj_mem_specialLineSubmonoid finite_E17 P
        ((mem_intCone_E17_iff _).mpr (by decide))
    rw [hu53]
    refine mem_msgSet_iff.mpr ⟨h1_mem, fun h ↦ by have := congrFun h 0; simp at this,
      fun y _ hy0 hle ↦ ?_⟩
    obtain ⟨c, _, hc⟩ := leMonoid_iff.mp hle
    have hc0 := congrFun hc 0; simp at hc0
    have hy1 : 1 ≤ y 0 := Nat.pos_of_ne_zero fun hyz ↦ hy0 (by ext i; fin_cases i; exact hyz)
    ext i; fin_cases i; simp; omega
  have hT2_car : (lineDeformSemigroup isIncomparable_E17 hrays hτ P h53 hspec 2 : Set (Fin 2 → ℕ)) =
      {x ∈ bigSemigroup E17 | ¬ ∃ i ≤ 2, x = ![5, 3] + i • ![3, 2]} := by
    rw [lineDeformSemigroup_def, hrayGen32]
  have hT3_car : (lineDeformSemigroup isIncomparable_E17 hrays hτ P h53 hspec 3 : Set (Fin 2 → ℕ)) =
      {x ∈ bigSemigroup E17 | ¬ ∃ i ≤ 3, x = ![5, 3] + i • ![3, 2]} := by
    rw [lineDeformSemigroup_def, hrayGen32]
  obtain ⟨hT2_ST, hT2_gen, _⟩ := prop_lineDeformSemigroup isIncomparable_E17 hrays hτ P h53 hspec 2
  obtain ⟨hT3_ST, hT3_gen, _⟩ := prop_lineDeformSemigroup isIncomparable_E17 hrays hτ P h53 hspec 3
  refine ⟨isIncomparable_E17, hgaps, hgenus, hextraR, (mem_E17_iff _).mpr (by decide),
    fun h ↦ by rw [hextraR] at h; rcases h with h | h <;> (have := congrFun h 0; simp at this),
    hrays, hτ, P, h53, hspec,
    ⟨hT2_ST, by rw [hT2_gen, hgenus], ?_⟩,
    ⟨hT3_ST, by rw [hT3_gen, hgenus], ?_⟩⟩
  · simpa using msg_and_extraGens_T 2 (Or.inl rfl) _ hT2_car
  · simpa using msg_and_extraGens_T 3 (Or.inr rfl) _ hT3_car

end Papers.arxiv_2606_28420

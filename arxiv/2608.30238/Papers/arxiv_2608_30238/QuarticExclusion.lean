module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Morse, "Unrestricted Boolean
   Multiplicative Complexity of Four-Term Binary Polynomial Multiplication: Rational Places,
   Hasse Jets, and the Failure of Nonlinear Feedback", arXiv:2608.30238,
   https://arxiv.org/abs/2608.30238. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_30238.TargetWedgeSlice
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Quartic Seed Exclusion (Section 6)

Formalizes Section 6 of the paper (**Proposition `prop:quartic`**):

* Low--low branch (`quartic_low_low_exclusion`): if a seed `g = u * v` (`u, v ∈ Aff + R4`) has
  `π₄(g) ≠ 0`, then no low--low product `u' * v'` (`u', v' ∈ Aff + R4`) is useful over
  `V_4 = (Aff + R4) + ⟨g⟩`.
* `g`-using branch (`quartic_g_using_exclusion`): no product `p * q` (`p, q ∈ V_4`) using `g`
  is useful over `V_4 = (Aff + R4) + ⟨g⟩` when `π₄(g) ≠ 0`.
* **Proposition `prop:quartic`** (`quartic_exclusion`): any seed `g = u * v` (`u, v ∈ Aff + R4`)
  admitting at least one useful gate over `(Aff + R4) + ⟨g⟩` satisfies `π₄(g) = 0`.
-/

public section

namespace Papers.arxiv_2608_30238

open Finset BoolANF
open scoped Matrix

/-! ## Shared helpers for `Aff + R4` and `BoolANF (Fin 6)` -/

section QuarticHelpers

private theorem quadPart_eq_zero_of_mem_affSpace {n : ℕ} {f : BoolANF (Fin n)}
    (hf : f ∈ affSpace (Fin n)) : quadPart f = 0 := by
  ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
  intro h2; exact (mem_degLe_iff.mp hf) S (by omega)

private theorem quadPart_mem_R4 {f : BoolANF (Fin 8)} (hf : f ∈ affSpace (Fin 8) ⊔ R4) :
    quadPart f ∈ R4 := by
  rcases Submodule.mem_sup.mp hf with ⟨a, ha, r, hr, rfl⟩
  rw [map_add, quadPart_eq_zero_of_mem_affSpace ha, zero_add,
    homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 (R4_le_T4 hr))]
  exact hr

private theorem mem_degLe_two_of_mem_aff_R4 {f : BoolANF (Fin 8)}
    (hf : f ∈ affSpace (Fin 8) ⊔ R4) : f ∈ degLe (Fin 8) 2 :=
  (sup_le (degLe_mono (by omega))
    ((R4_le_T4.trans (mulTargetSpace_le_homogSpace 4)).trans (homogSpace_le_degLe 2))) hf

private theorem mem_degLe_two_of_mem_aff_T4 {f : BoolANF (Fin 8)}
    (hf : f ∈ affSpace (Fin 8) ⊔ T4) : f ∈ degLe (Fin 8) 2 :=
  (sup_le (degLe_mono (by omega))
    ((mulTargetSpace_le_homogSpace 4).trans (homogSpace_le_degLe 2))) hf

private theorem four_le_altRank_of_mem_T4_not_R4 {t : BoolANF (Fin 8)}
    (ht : t ∈ T4) (hnot : t ∉ R4) : 4 ≤ altRank t := by
  rcases mem_T4_iff.mp ht with ⟨c, rfl⟩
  rw [altRank_targetForm]
  by_contra hlt
  have hrk1 : (hankelMatrix c).rank ≤ 1 := by omega
  rcases hankel_rank_le_one_of_rank hrk1 with rfl | rfl | rfl | rfl
  · exact hnot (targetForm_zero ▸ Submodule.zero_mem R4)
  · exact hnot (r0_eq_targetForm ▸ r0_mem_R4)
  · exact hnot (rInf_eq_targetForm ▸ rInf_mem_R4)
  · exact hnot (r1_eq_targetForm ▸ r1_mem_R4)

/-- Automorphism action on `quadPart` for elements of `Aff + R4` (and `Aff + T4`). -/
private theorem quadPart_aut_of_mem_aff_T4 (φ : BoolANF (Fin 8) ≃ₐ[ZMod 2] BoolANF (Fin 8))
    (hφA : ∀ f ∈ affSpace (Fin 8), φ f ∈ affSpace (Fin 8))
    (hφT : ∀ f ∈ T4, φ f ∈ T4)
    {f : BoolANF (Fin 8)} (hf : f ∈ affSpace (Fin 8) ⊔ T4) :
    quadPart (φ f) = φ (quadPart f) := by
  rcases Submodule.mem_sup.mp hf with ⟨a, ha, t, ht, rfl⟩
  rw [map_add, map_add, map_add, quadPart_eq_zero_of_mem_affSpace ha,
    quadPart_eq_zero_of_mem_affSpace (hφA a ha), zero_add, zero_add,
    homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 ht),
    homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 (hφT t ht))]

/-- Shifting an extension generator by an element already in `V` preserves usefulness. -/
private theorem isUsefulExt_add_mem {n : ℕ} {T V : Submodule (ZMod 2) (BoolANF (Fin n))}
    (hV : affSpace (Fin n) ≤ V) {x v : BoolANF (Fin n)} (hv : v ∈ V) :
    IsUsefulExt T V (x + v) ↔ IsUsefulExt T V x := by
  rw [isUsefulExt_iff_exists_target hV, isUsefulExt_iff_exists_target hV]
  constructor
  · rintro ⟨t, htT, htnot, w, hw, hEq⟩
    exact ⟨t, htT, htnot, v + w, Submodule.add_mem _ hv hw, by
      calc x + (v + w) = (x + v) + w := (add_assoc _ _ _).symm
        _ = t := hEq⟩
  · rintro ⟨t, htT, htnot, w, hw, hEq⟩
    exact ⟨t, htT, htnot, v + w, Submodule.add_mem _ hv hw, by
      calc (x + v) + (v + w) = x + (v + v) + w := by abel
        _ = x + w := by rw [add_self, add_zero]
        _ = t := hEq⟩

/-- Classification of the 7 two-dimensional planes in `R4` via their normal vector in `𝔽₂³`:
every independent pair `(Q, C)` in `R4` spans one of the 7 explicit planes. -/
private theorem R4_plane_cases {Q C : BoolANF (Fin 8)} (hQ : Q ∈ R4) (hC : C ∈ R4)
    (hQC : wedge Q C ≠ 0) :
    (Q ∈ Submodule.span (ZMod 2) {r0, r1} ∧ C ∈ Submodule.span (ZMod 2) {r0, r1}) ∨
    (Q ∈ Submodule.span (ZMod 2) {r0, rInf} ∧ C ∈ Submodule.span (ZMod 2) {r0, rInf}) ∨
    (Q ∈ Submodule.span (ZMod 2) {rInf, r1} ∧ C ∈ Submodule.span (ZMod 2) {rInf, r1}) ∨
    (Q ∈ Submodule.span (ZMod 2) {r0, r1 + rInf} ∧
      C ∈ Submodule.span (ZMod 2) {r0, r1 + rInf}) ∨
    (Q ∈ Submodule.span (ZMod 2) {r1, r0 + rInf} ∧
      C ∈ Submodule.span (ZMod 2) {r1, r0 + rInf}) ∨
    (Q ∈ Submodule.span (ZMod 2) {rInf, r0 + r1} ∧
      C ∈ Submodule.span (ZMod 2) {rInf, r0 + r1}) ∨
    (Q ∈ Submodule.span (ZMod 2) {r0 + r1, r0 + rInf} ∧
      C ∈ Submodule.span (ZMod 2) {r0 + r1, r0 + rInf}) := by
  rcases mem_R4_iff.mp hQ with ⟨a0, a1, ai, rfl⟩
  rcases mem_R4_iff.mp hC with ⟨b0, b1, bi, rfl⟩
  let n0 : ZMod 2 := a1 * bi + ai * b1
  let n1 : ZMod 2 := a0 * bi + ai * b0
  let ni : ZMod 2 := a0 * b1 + a1 * b0
  have hnorm_a : n0 * a0 + n1 * a1 + ni * ai = 0 := by
    dsimp only [n0, n1, ni]
    have h2 : (2 : ZMod 2) = 0 := by decide
    ring_nf; simp [h2]
  have hnorm_b : n0 * b0 + n1 * b1 + ni * bi = 0 := by
    dsimp only [n0, n1, ni]
    have h2 : (2 : ZMod 2) = 0 := by decide
    ring_nf; simp [h2]
  have hnorm_ne : ¬ (n0 = 0 ∧ n1 = 0 ∧ ni = 0) := by
    rintro ⟨h0, h1, hi⟩
    apply hQC
    have h00 : wedge r0 r0 = 0 := wedge_self_eq_zero
      ((mem_homogSpace_iff.mp (mulTargetSpace_le_homogSpace 4 (R4_le_T4 r0_mem_R4))) ∅ (by decide))
    have h11 : wedge r1 r1 = 0 := wedge_self_eq_zero
      ((mem_homogSpace_iff.mp (mulTargetSpace_le_homogSpace 4 (R4_le_T4 r1_mem_R4))) ∅ (by decide))
    have hii : wedge rInf rInf = 0 := wedge_self_eq_zero
      ((mem_homogSpace_iff.mp (mulTargetSpace_le_homogSpace 4 (R4_le_T4 rInf_mem_R4))) ∅
        (by decide))
    have hexp :
        wedge (a0 • r0 + a1 • r1 + ai • rInf) (b0 • r0 + b1 • r1 + bi • rInf) =
        ni • wedge r0 r1 + n1 • wedge r0 rInf + n0 • wedge r1 rInf := by
      dsimp only [n0, n1, ni]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h00, h11, hii,
        smul_zero, add_zero, zero_add, smul_add, smul_smul, add_smul]
      rw [wedge_comm r1 r0, wedge_comm rInf r0, wedge_comm rInf r1,
        mul_comm b0 a1, mul_comm b0 ai, mul_comm b1 a0, mul_comm b1 ai,
        mul_comm bi a0, mul_comm bi a1]
      abel
    rw [hexp, h0, h1, hi]; simp
  have hmem : ∀ (x0 x1 xi : ZMod 2), n0 * x0 + n1 * x1 + ni * xi = 0 →
      (n0 = 0 ∧ n1 = 0 ∧ ni = 1 → x0 • r0 + x1 • r1 + xi • rInf ∈
        Submodule.span (ZMod 2) {r0, r1}) ∧
      (n0 = 0 ∧ n1 = 1 ∧ ni = 0 → x0 • r0 + x1 • r1 + xi • rInf ∈
        Submodule.span (ZMod 2) {r0, rInf}) ∧
      (n0 = 1 ∧ n1 = 0 ∧ ni = 0 → x0 • r0 + x1 • r1 + xi • rInf ∈
        Submodule.span (ZMod 2) {rInf, r1}) ∧
      (n0 = 0 ∧ n1 = 1 ∧ ni = 1 → x0 • r0 + x1 • r1 + xi • rInf ∈
        Submodule.span (ZMod 2) {r0, r1 + rInf}) ∧
      (n0 = 1 ∧ n1 = 0 ∧ ni = 1 → x0 • r0 + x1 • r1 + xi • rInf ∈
        Submodule.span (ZMod 2) {r1, r0 + rInf}) ∧
      (n0 = 1 ∧ n1 = 1 ∧ ni = 0 → x0 • r0 + x1 • r1 + xi • rInf ∈
        Submodule.span (ZMod 2) {rInf, r0 + r1}) ∧
      (n0 = 1 ∧ n1 = 1 ∧ ni = 1 → x0 • r0 + x1 • r1 + xi • rInf ∈
        Submodule.span (ZMod 2) {r0 + r1, r0 + rInf}) := by
    intro x0 x1 xi hdot
    have hzadd : ∀ u v : ZMod 2, u + v = 0 → u = v := by decide
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨h0, h1, hi⟩
      rw [h0, h1, hi] at hdot; simp only [zero_mul, one_mul, zero_add] at hdot
      rw [Submodule.mem_span_pair]; exact ⟨x0, x1, by simp [hdot]⟩
    · rintro ⟨h0, h1, hi⟩
      rw [h0, h1, hi] at hdot; simp only [zero_mul, one_mul, zero_add, add_zero] at hdot
      rw [Submodule.mem_span_pair]; exact ⟨x0, xi, by simp [hdot]⟩
    · rintro ⟨h0, h1, hi⟩
      rw [h0, h1, hi] at hdot; simp only [zero_mul, one_mul, add_zero] at hdot
      rw [Submodule.mem_span_pair]; exact ⟨xi, x1, by simp [hdot, add_comm]⟩
    · rintro ⟨h0, h1, hi⟩
      rw [h0, h1, hi] at hdot; simp only [zero_mul, one_mul, zero_add] at hdot
      have h1i : x1 = xi := hzadd _ _ hdot
      rw [Submodule.mem_span_pair]; exact ⟨x0, xi, by simp [h1i, smul_add, add_assoc]⟩
    · rintro ⟨h0, h1, hi⟩
      rw [h0, h1, hi] at hdot; simp only [zero_mul, one_mul, add_zero] at hdot
      have h0i : x0 = xi := hzadd _ _ hdot
      rw [Submodule.mem_span_pair]
      exact ⟨x1, xi, by rw [h0i, smul_add]; abel⟩
    · rintro ⟨h0, h1, hi⟩
      rw [h0, h1, hi] at hdot; simp only [zero_mul, one_mul, add_zero] at hdot
      have h01 : x0 = x1 := hzadd _ _ hdot
      rw [Submodule.mem_span_pair]
      exact ⟨xi, x1, by rw [h01, smul_add]; abel⟩
    · rintro ⟨h0, h1, hi⟩
      rw [h0, h1, hi] at hdot; simp only [one_mul] at hdot
      have h0eq : x0 = x1 + xi := by
        have := congr_arg (fun z ↦ z + x0) hdot
        have h2 : ∀ u : ZMod 2, u + u = 0 := by decide
        have : x1 + xi = x0 := by
          calc x1 + xi = (x0 + x1 + xi) + x0 := by
                calc x1 + xi = (x0 + x0) + (x1 + xi) := by rw [h2, zero_add]
                  _ = (x0 + x1 + xi) + x0 := by abel
            _ = 0 + x0 := by rw [hdot]
            _ = x0 := zero_add _
        exact this.symm
      rw [Submodule.mem_span_pair]
      exact ⟨x1, xi, by rw [h0eq, add_smul, smul_add, smul_add]; abel⟩
  have hma := hmem a0 a1 ai hnorm_a
  have hmb := hmem b0 b1 bi hnorm_b
  rcases zmod2_eq_zero_or_one n0 with h0 | h0 <;>
    rcases zmod2_eq_zero_or_one n1 with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one ni with hi | hi
  · exact absurd ⟨h0, h1, hi⟩ hnorm_ne
  · exact Or.inl ⟨hma.1 ⟨h0, h1, hi⟩, hmb.1 ⟨h0, h1, hi⟩⟩
  · exact Or.inr (Or.inl ⟨hma.2.1 ⟨h0, h1, hi⟩, hmb.2.1 ⟨h0, h1, hi⟩⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hma.2.2.2.1 ⟨h0, h1, hi⟩, hmb.2.2.2.1 ⟨h0, h1, hi⟩⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨hma.2.2.1 ⟨h0, h1, hi⟩, hmb.2.2.1 ⟨h0, h1, hi⟩⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hma.2.2.2.2.1 ⟨h0, h1, hi⟩, hmb.2.2.2.2.1 ⟨h0, h1, hi⟩⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hma.2.2.2.2.2.1 ⟨h0, h1, hi⟩, hmb.2.2.2.2.2.1 ⟨h0, h1, hi⟩⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hma.2.2.2.2.2.2 ⟨h0, h1, hi⟩, hmb.2.2.2.2.2.2 ⟨h0, h1, hi⟩⟩)))))

end QuarticHelpers

/-! ## Low--low branch of Proposition `prop:quartic` -/

section QuarticLowLow

/-- Canonical low--low quartic contradiction when `(Q, C)` is one of the 3 canonical orbit
representatives `(r_0, r_1)`, `(r_0, r_1 + r_∞)`, or `(r_0 + r_1, r_0 + r_∞)`. -/
private theorem quartic_low_low_canonical {u v u' v' : BoolANF (Fin 8)}
    (hu : u ∈ affSpace (Fin 8) ⊔ R4) (hv : v ∈ affSpace (Fin 8) ⊔ R4)
    (hu' : u' ∈ affSpace (Fin 8) ⊔ R4) (hv' : v' ∈ affSpace (Fin 8) ⊔ R4)
    (hQ : quadPart u' = quadPart u) (hC : quadPart v' = quadPart v)
    (horbit : (quadPart u = r0 ∧ quadPart v = r1) ∨
      (quadPart u = r0 ∧ quadPart v = r1 + rInf) ∨
      (quadPart u = r0 + r1 ∧ quadPart v = r0 + rInf))
    {t w : BoolANF (Fin 8)} (htT : t ∈ T4) (htnot : t ∉ R4) (hw : w ∈ affSpace (Fin 8) ⊔ R4)
    (hsum : u' * v' + u * v + w = t) : False := by
  have hdiff_aff : ∀ {f₁ f₂ : BoolANF (Fin 8)},
      f₁ ∈ affSpace (Fin 8) ⊔ R4 → f₂ ∈ affSpace (Fin 8) ⊔ R4 →
      quadPart f₁ = quadPart f₂ → f₁ + f₂ ∈ affSpace (Fin 8) := by
    intro f₁ f₂ hf₁ hf₂ hq
    rcases Submodule.mem_sup.mp hf₁ with ⟨a1, ha1, r1', hr1', rfl⟩
    rcases Submodule.mem_sup.mp hf₂ with ⟨a2, ha2, r2', hr2', rfl⟩
    have hr12 : r1' = r2' := by
      have h1 := homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 (R4_le_T4 hr1'))
      have h2 := homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 (R4_le_T4 hr2'))
      rw [map_add, map_add, quadPart_eq_zero_of_mem_affSpace ha1,
        quadPart_eq_zero_of_mem_affSpace ha2, zero_add, zero_add, h1, h2] at hq
      exact hq
    subst hr12
    have : a1 + r1' + (a2 + r1') = a1 + a2 := by
      calc a1 + r1' + (a2 + r1') = (a1 + a2) + (r1' + r1') := by abel
        _ = a1 + a2 := by rw [add_self, add_zero]
    rw [this]; exact Submodule.add_mem _ ha1 ha2
  have hdu_aff : u' + u ∈ affSpace (Fin 8) := hdiff_aff hu' hu hQ
  have hdv_aff : v' + v ∈ affSpace (Fin 8) := hdiff_aff hv' hv hC
  let x : Fin 8 → ZMod 2 := (u' + u).linVec
  let y : Fin 8 → ZMod 2 := (v' + v).linVec
  let αx : ZMod 2 := (u' + u).coeff ∅
  let βy : ZMod 2 := (v' + v).coeff ∅
  have hu'_eq : u' = u + (αx • (1 : BoolANF (Fin 8)) + linForm x) := by
    have := eq_const_add_linForm_of_mem_affSpace hdu_aff
    calc u' = u + (u' + u) := by rw [add_comm u' u, ← add_assoc, add_self, zero_add]
      _ = u + (αx • 1 + linForm x) := by rw [this]
  have hv'_eq : v' = v + (βy • (1 : BoolANF (Fin 8)) + linForm y) := by
    have := eq_const_add_linForm_of_mem_affSpace hdv_aff
    calc v' = v + (v' + v) := by rw [add_comm v' v, ← add_assoc, add_self, zero_add]
      _ = v + (βy • 1 + linForm y) := by rw [this]
  rcases Submodule.mem_sup.mp hu with ⟨au, hau, qu, hqu, rfl⟩
  rcases Submodule.mem_sup.mp hv with ⟨av, hav, cv, hcv, rfl⟩
  have hqu_eq : qu = quadPart (au + qu) := by
    rw [map_add, quadPart_eq_zero_of_mem_affSpace hau, zero_add,
      homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 (R4_le_T4 hqu))]
  have hcv_eq : cv = quadPart (av + cv) := by
    rw [map_add, quadPart_eq_zero_of_mem_affSpace hav, zero_add,
      homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 (R4_le_T4 hcv))]
  rw [← hqu_eq] at horbit
  rw [← hcv_eq] at horbit
  have hdiff_exp : u' * v' + (au + qu) * (av + cv) =
      (αx • (1 : BoolANF (Fin 8)) + linForm x) * av +
      (βy • (1 : BoolANF (Fin 8)) + linForm y) * au +
      (αx • (1 : BoolANF (Fin 8)) + linForm x) * (βy • (1 : BoolANF (Fin 8)) + linForm y) +
      αx • cv + βy • qu + (linForm x * cv + linForm y * qu) := by
    rw [hu'_eq, hv'_eq]
    have hchar : (2 : BoolANF (Fin 8)) = 0 := by rw [← one_add_one_eq_two]; exact add_self 1
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    ring_nf; simp [hchar]; abel
  have hdeg2_diff : u' * v' + (au + qu) * (av + cv) ∈ degLe (Fin 8) 2 := by
    have heq : u' * v' + (au + qu) * (av + cv) = t + w := by
      rw [← hsum, add_assoc, add_self, add_zero]
    rw [heq]
    exact Submodule.add_mem _ (homogSpace_le_degLe 2 (mulTargetSpace_le_homogSpace 4 htT))
      (mem_degLe_two_of_mem_aff_R4 hw)
  have hcub_zero : wedge (linForm x) cv + wedge (linForm y) qu = 0 := by
    have h3 : homogPart 3 (u' * v' + (au + qu) * (av + cv)) = 0 := by
      ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
      intro h3'; exact (mem_degLe_iff.mp hdeg2_diff) S (by omega)
    have hlow3 : ∀ f ∈ degLe (Fin 8) 2, homogPart 3 f = 0 := fun f hf ↦ by
      ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
      intro h3'; exact (mem_degLe_iff.mp hf) S (by omega)
    have h1 : (αx • (1 : BoolANF (Fin 8)) + linForm x) * av ∈ degLe (Fin 8) 2 :=
      mul_mem_degLe (Submodule.add_mem _ (Submodule.smul_mem _ _ one_mem_affSpace)
        (linForm_mem_affSpace _)) hav
    have h2 : (βy • (1 : BoolANF (Fin 8)) + linForm y) * au ∈ degLe (Fin 8) 2 :=
      mul_mem_degLe (Submodule.add_mem _ (Submodule.smul_mem _ _ one_mem_affSpace)
        (linForm_mem_affSpace _)) hau
    have h3m : (αx • (1 : BoolANF (Fin 8)) + linForm x) *
        (βy • (1 : BoolANF (Fin 8)) + linForm y) ∈ degLe (Fin 8) 2 :=
      mul_mem_degLe (Submodule.add_mem _ (Submodule.smul_mem _ _ one_mem_affSpace)
        (linForm_mem_affSpace _)) (Submodule.add_mem _ (Submodule.smul_mem _ _ one_mem_affSpace)
        (linForm_mem_affSpace _))
    have h4m : αx • cv ∈ degLe (Fin 8) 2 :=
      Submodule.smul_mem _ _ (homogSpace_le_degLe 2 (mulTargetSpace_le_homogSpace 4 (R4_le_T4 hcv)))
    have h5m : βy • qu ∈ degLe (Fin 8) 2 :=
      Submodule.smul_mem _ _ (homogSpace_le_degLe 2 (mulTargetSpace_le_homogSpace 4 (R4_le_T4 hqu)))
    rw [hdiff_exp, map_add, map_add, map_add, map_add, map_add, map_add,
      hlow3 _ h1, hlow3 _ h2, hlow3 _ h3m, hlow3 _ h4m, hlow3 _ h5m,
      zero_add, zero_add, zero_add, zero_add, zero_add] at h3
    have hwx : homogPart 3 (linForm x * cv) = wedge (linForm x) cv := by
      have := homogPart_mul_top (p := 1) (q := 2) (linForm_mem_affSpace x)
        (homogSpace_le_degLe 2 (mulTargetSpace_le_homogSpace 4 (R4_le_T4 hcv)))
      rwa [homogPart_eq_self_of_mem (linForm_mem_linSpace x),
        homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 (R4_le_T4 hcv))] at this
    have hwy : homogPart 3 (linForm y * qu) = wedge (linForm y) qu := by
      have := homogPart_mul_top (p := 1) (q := 2) (linForm_mem_affSpace y)
        (homogSpace_le_degLe 2 (mulTargetSpace_le_homogSpace 4 (R4_le_T4 hqu)))
      rwa [homogPart_eq_self_of_mem (linForm_mem_linSpace y),
        homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 (R4_le_T4 hqu))] at this
    rwa [hwx, hwy] at h3
  have hxy_case :
      (linForm x * cv + linForm y * qu ∈ R4) ∧
      ((x = 0 ∨ y = 0) ∨ (x ∈ P1 ∧ y ∈ P0)) := by
    rcases horbit with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hcub_zero ⊢
      have hdir : wedge (linForm y) r0 + wedge (linForm x) r1 + wedge (linForm 0) rInf = 0 := by
        simpa [add_comm] using hcub_zero
      obtain ⟨hyP0, hxP1, _⟩ := cubic_rationalPlace_direct_sum hdir
      exact ⟨Submodule.add_mem _ (linForm_mul_r1_of_mem_P1 hxP1) (linForm_mul_r0_of_mem_P0 hyP0),
        Or.inr ⟨hxP1, hyP0⟩⟩
    · rw [h1, h2] at hcub_zero ⊢
      have hdir : wedge (linForm y) r0 + wedge (linForm x) r1 + wedge (linForm x) rInf = 0 := by
        rw [map_add] at hcub_zero; simpa [add_assoc, add_comm, add_left_comm] using hcub_zero
      obtain ⟨hyP0, hxP1, hxPInf⟩ := cubic_rationalPlace_direct_sum hdir
      have hx0 : x = 0 :=
        (P0_P1_PInf_disjoint hxPInf hxP1 (by
          have hxx : x + x = 0 := by funext i; exact CharTwo.add_self_eq_zero (x i)
          rw [hxx]; exact Submodule.zero_mem _)).1
      rw [hx0]
      exact ⟨by simpa using linForm_mul_r0_of_mem_P0 hyP0, Or.inl (Or.inl rfl)⟩
    · rw [h1, h2] at hcub_zero ⊢
      have hdir : wedge (linForm (x + y)) r0 + wedge (linForm y) r1 + wedge (linForm x) rInf =
        0 := by
        rw [linForm_add, map_add, LinearMap.add_apply]
        rw [map_add, map_add] at hcub_zero
        rw [← hcub_zero]; abel
      obtain ⟨hxyP0, hyP1, hxPInf⟩ := cubic_rationalPlace_direct_sum hdir
      obtain ⟨hx0, hy0⟩ := P0_P1_PInf_disjoint hxPInf hyP1 hxyP0
      rw [hx0, hy0]
      exact ⟨by simp, Or.inl (Or.inl rfl)⟩
  rcases Submodule.mem_sup.mp hw with ⟨aw, haw, rw', hrw', rfl⟩
  have hq_quad : ∃ ℓ₁ ℓ₂ : Fin 8 → ZMod 2,
      t + (αx • cv + βy • qu + (linForm x * cv + linForm y * qu) + rw') =
        wedge (linForm x) (linForm ℓ₁) + wedge (linForm y) (linForm ℓ₂) := by
    let ℓ₁ : Fin 8 → ZMod 2 := av.linVec + y
    let ℓ₂ : Fin 8 → ZMod 2 := au.linVec
    refine ⟨ℓ₁, ℓ₂, ?_⟩
    have hq_eq := congr_arg quadPart hsum
    rw [map_add, map_add, map_add, quadPart_eq_zero_of_mem_affSpace haw, zero_add,
      homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 (R4_le_T4 hrw')),
      homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 htT)] at hq_eq
    have hq_diff : quadPart (u' * v' + (au + qu) * (av + cv)) =
        wedge (linForm x) (linForm ℓ₁) + wedge (linForm y) (linForm ℓ₂) +
        (αx • cv + βy • qu + (linForm x * cv + linForm y * qu)) := by
      have h1 : quadPart ((αx • (1 : BoolANF (Fin 8)) + linForm x) * av) =
          wedge (linForm x) (linForm av.linVec) := by
        conv_lhs => rw [eq_const_add_linForm_of_mem_affSpace hav]
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
          map_add, map_smul, quadPart_eq_zero_of_mem_affSpace one_mem_affSpace,
          quadPart_eq_zero_of_mem_affSpace (linForm_mem_affSpace _), smul_zero, zero_add]
        exact quadPart_mul_lin (linForm_mem_linSpace _) (linForm_mem_linSpace _)
      have h2 : quadPart ((βy • (1 : BoolANF (Fin 8)) + linForm y) * au) =
          wedge (linForm y) (linForm au.linVec) := by
        conv_lhs => rw [eq_const_add_linForm_of_mem_affSpace hau]
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
          map_add, map_smul, quadPart_eq_zero_of_mem_affSpace one_mem_affSpace,
          quadPart_eq_zero_of_mem_affSpace (linForm_mem_affSpace _), smul_zero, zero_add]
        exact quadPart_mul_lin (linForm_mem_linSpace _) (linForm_mem_linSpace _)
      have h3 : quadPart ((αx • (1 : BoolANF (Fin 8)) + linForm x) *
          (βy • (1 : BoolANF (Fin 8)) + linForm y)) = wedge (linForm x) (linForm y) := by
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
          map_add, map_smul, quadPart_eq_zero_of_mem_affSpace one_mem_affSpace,
          quadPart_eq_zero_of_mem_affSpace (linForm_mem_affSpace _), smul_zero, zero_add]
        exact quadPart_mul_lin (linForm_mem_linSpace _) (linForm_mem_linSpace _)
      have hR_hom : ∀ r ∈ R4, quadPart r = r := fun r hr ↦
        homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 (R4_le_T4 hr))
      rw [hdiff_exp, map_add, map_add, map_add, map_add, map_add, h1, h2, h3,
        hR_hom _ (Submodule.smul_mem _ _ hcv), hR_hom _ (Submodule.smul_mem _ _ hqu),
        hR_hom _ hxy_case.1]
      have hlin1 : linForm ℓ₁ = linForm av.linVec + linForm y := linForm_add _ _
      rw [hlin1, map_add]
      abel
    rw [← map_add, hq_diff] at hq_eq
    rw [← hq_eq]
    calc (wedge (linForm x) (linForm ℓ₁) + wedge (linForm y) (linForm ℓ₂) +
            (αx • cv + βy • qu + (linForm x * cv + linForm y * qu)) + rw') +
          (αx • cv + βy • qu + (linForm x * cv + linForm y * qu) + rw')
        = wedge (linForm x) (linForm ℓ₁) + wedge (linForm y) (linForm ℓ₂) +
            ((αx • cv + βy • qu + (linForm x * cv + linForm y * qu) + rw') +
             (αx • cv + βy • qu + (linForm x * cv + linForm y * qu) + rw')) := by abel
      _ = _ := by rw [add_self, add_zero]
  obtain ⟨ℓ₁, ℓ₂, hdecomp⟩ := hq_quad
  let rShift := αx • cv + βy • qu + (linForm x * cv + linForm y * qu) + rw'
  have hrShift_R4 : rShift ∈ R4 :=
    Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ hcv) (Submodule.smul_mem _ _ hqu)) hxy_case.1) hrw'
  let t' := t + rShift
  have ht'_T4 : t' ∈ T4 := Submodule.add_mem _ htT (R4_le_T4 hrShift_R4)
  have ht'_notR4 : t' ∉ R4 := fun h ↦ htnot (by
    have : t = t' + rShift := by simp [t', add_assoc]
    rw [this]; exact Submodule.add_mem _ h hrShift_R4)
  have ht'_ne0 : t' ≠ 0 := fun h ↦ ht'_notR4 (h ▸ Submodule.zero_mem R4)
  have ht'_eq : t' = wedge (linForm x) (linForm ℓ₁) + wedge (linForm y) (linForm ℓ₂) := hdecomp
  have hdec_contra : IsDecomposable t' → False := fun hdec ↦ by
    rcases rankOne_target_nonzero ht'_T4 ht'_ne0 hdec with h | h | h
    · exact ht'_notR4 (h ▸ r0_mem_R4)
    · exact ht'_notR4 (h ▸ r1_mem_R4)
    · exact ht'_notR4 (h ▸ rInf_mem_R4)
  have hx0_contra : x = 0 → False := fun hx0 ↦
    hdec_contra (isDecomposable_iff.mpr ⟨y, ℓ₂, by
      rw [hx0, linForm_zero, map_zero, LinearMap.zero_apply, zero_add] at ht'_eq; exact ht'_eq⟩)
  have hy0_contra : y = 0 → False := fun hy0 ↦
    hdec_contra (isDecomposable_iff.mpr ⟨x, ℓ₁, by
      rw [hy0, linForm_zero, map_zero, LinearMap.zero_apply, add_zero] at ht'_eq; exact ht'_eq⟩)
  rcases hxy_case.2 with (hx0 | hy0) | ⟨hxP1, hyP0⟩
  · exact hx0_contra hx0
  · exact hy0_contra hy0
  · by_cases hx0 : x = 0
    · exact hx0_contra hx0
    · by_cases hy0 : y = 0
      · exact hy0_contra hy0
      · rcases mem_T4_iff.mp ht'_T4 with ⟨c, hc⟩
        have hrk4_le : altRank t' ≤ 4 := by
          rw [ht'_eq]
          exact (altRank_add_le _ _).trans
            (add_le_add (altRank_wedge_linForm_le_two x ℓ₁) (altRank_wedge_linForm_le_two y ℓ₂))
        have hH_le2 : (hankelMatrix c).rank ≤ 2 := by
          rw [hc, altRank_targetForm] at hrk4_le; omega
        have hsupp_info := rankTwo_outside_R4_support hH_le2 (hc ▸ ht'_notR4)
        have hrk4 : altRank t' = 4 := by rw [hc]; exact hsupp_info.1
        have hxy_ne : x ≠ y := fun hxy ↦
          hx0 (P0_P1_PInf_disjoint (Submodule.zero_mem PInf) hxP1
            (by rw [zero_add, hxy]; exact hyP0)).2
        have hU_dim : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({x, y} :
            Set (Fin 8 → ZMod 2))) = 2 := by
          have hli : LinearIndependent (ZMod 2) ![x, y] := by
            rw [Fintype.linearIndependent_iff]; intro g hg i
            rw [Fin.sum_univ_two] at hg
            rcases zmod2_eq_zero_or_one (g 0) with h0 | h0 <;>
              rcases zmod2_eq_zero_or_one (g 1) with h1 | h1
            · fin_cases i <;> assumption
            · simp only [h0, h1, zero_smul, one_smul, zero_add, Matrix.cons_val_zero,
                Matrix.cons_val_one] at hg; exact absurd hg hy0
            · simp only [h0, h1, zero_smul, one_smul, add_zero, Matrix.cons_val_zero,
                Matrix.cons_val_one] at hg; exact absurd hg hx0
            · simp only [h0, h1, one_smul, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
              exfalso; apply hxy_ne
              funext k; have hk := congr_fun hg k; simp only [Pi.add_apply, Pi.zero_apply] at hk
              have hz : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
              exact hz _ _ hk
          have hrange : Submodule.span (ZMod 2) ({x, y} : Set (Fin 8 → ZMod 2)) =
              Submodule.span (ZMod 2) (Set.range ![x, y]) := by
            congr 1; ext v; simp [or_comm]
          rw [hrange, finrank_span_eq_card hli, Fintype.card_fin]
        have hU_le : Submodule.span (ZMod 2) ({x, y} : Set (Fin 8 → ZMod 2)) ≤ altSupp t' := by
          refine rank_four_support hrk4 hU_dim ?_
          rw [ht'_eq]
          exact Submodule.add_mem _
            (wedge_mem_wedgeWithSubspace (Submodule.subset_span (Set.mem_insert _ _)) ℓ₁)
            (wedge_mem_wedgeWithSubspace (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)) ℓ₂)
        exact no_ranktwo_supp_meets_P0_and_P1 hsupp_info.2 hyP0 hy0 hxP1 hx0
          ⟨hc ▸ hU_le (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)),
            hc ▸ hU_le (Submodule.subset_span (Set.mem_insert _ _))⟩

/-- Low--low branch of **Proposition `prop:quartic`**: if `g = u * v` has `homogPart 4 g ≠ 0`,
no low--low product `u' * v'` (`u', v' ∈ Aff + R4`) is useful over `(Aff + R4) ⊔ span {g}`. -/
private theorem quartic_low_low_exclusion {u v u' v' : BoolANF (Fin 8)}
    (hu : u ∈ affSpace (Fin 8) ⊔ R4) (hv : v ∈ affSpace (Fin 8) ⊔ R4)
    (hu' : u' ∈ affSpace (Fin 8) ⊔ R4) (hv' : v' ∈ affSpace (Fin 8) ⊔ R4)
    (h4 : homogPart 4 (u * v) ≠ 0)
    (huse : IsUsefulExt T4 ((affSpace (Fin 8) ⊔ R4) ⊔ Submodule.span (ZMod 2) {u * v}) (u' * v')) :
    False := by
  have hAff_le : affSpace (Fin 8) ≤ (affSpace (Fin 8) ⊔ R4) ⊔ Submodule.span (ZMod 2) {u * v} :=
    le_sup_left.trans le_sup_left
  obtain ⟨t, htT, htnotV, w, hwV, hwt⟩ :=
    (isUsefulExt_iff_exists_target hAff_le (u' * v')).mp huse
  rcases Submodule.mem_sup.mp hwV with ⟨w0, hw0, zg, hzg, rfl⟩
  rw [Submodule.mem_span_singleton] at hzg
  obtain ⟨γ, rfl⟩ := hzg
  rcases zmod2_eq_zero_or_one γ with rfl | rfl
  · simp only [zero_smul, add_zero] at hwt
    apply no_useful_ext_from_R4 hu' hv'
    rw [isUsefulExt_iff_exists_target le_sup_left]
    exact ⟨t, htT, fun ht0 ↦ htnotV (Submodule.mem_sup_left ht0), w0, hw0, hwt⟩
  · simp only [one_smul] at hwt
    have hsum : u' * v' + u * v + w0 = t := by
      simpa [add_assoc, add_comm, add_left_comm] using hwt
    have htnotR : t ∉ R4 := fun htR ↦ htnotV (Submodule.mem_sup_left (Submodule.mem_sup_right htR))
    have h4_eq : homogPart 4 (u * v) = wedge (quadPart u) (quadPart v) :=
      homogPart_mul_top (p := 2) (q := 2) (mem_degLe_two_of_mem_aff_R4 hu)
        (mem_degLe_two_of_mem_aff_R4 hv)
    have h4'_eq : homogPart 4 (u' * v') = wedge (quadPart u') (quadPart v') :=
      homogPart_mul_top (p := 2) (q := 2) (mem_degLe_two_of_mem_aff_R4 hu')
        (mem_degLe_two_of_mem_aff_R4 hv')
    have h4_match : wedge (quadPart u') (quadPart v') = wedge (quadPart u) (quadPart v) := by
      have h0 : homogPart 4 (u' * v' + u * v) = 0 := by
        have hdeg : u' * v' + u * v ∈ degLe (Fin 8) 2 := by
          have : u' * v' + u * v = t + w0 := by rw [← hsum, add_assoc, add_self, add_zero]
          rw [this]
          exact Submodule.add_mem _ (homogSpace_le_degLe 2 (mulTargetSpace_le_homogSpace 4 htT))
            (mem_degLe_two_of_mem_aff_R4 hw0)
        ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
        intro h4s; exact (mem_degLe_iff.mp hdeg) S (by omega)
      rw [map_add, h4_eq, h4'_eq] at h0
      calc wedge (quadPart u') (quadPart v')
          = (wedge (quadPart u') (quadPart v') + wedge (quadPart u) (quadPart v)) +
            wedge (quadPart u) (quadPart v) := by rw [add_assoc, add_self, add_zero]
        _ = wedge (quadPart u) (quadPart v) := by rw [h0, zero_add]
    have hQC : wedge (quadPart u) (quadPart v) ≠ 0 := h4_eq ▸ h4
    have hQu'_span : quadPart u' ∈ Submodule.span (ZMod 2) {quadPart u, quadPart v} := by
      apply mem_span_pair_R4_of_wedge_wedge_eq_zero (quadPart_mem_R4 hu) (quadPart_mem_R4 hv)
        (quadPart_mem_R4 hu') hQC
      rw [← h4_match, wedge_comm (quadPart u') (quadPart v'), wedge_assoc]
      have h0 : (quadPart u').coeff ∅ = 0 :=
        (mem_homogSpace_iff.mp (mulTargetSpace_le_homogSpace 4 (R4_le_T4 (quadPart_mem_R4 hu'))))
          ∅ (by decide)
      rw [wedge_self_eq_zero h0, map_zero]
    have hQv'_span : quadPart v' ∈ Submodule.span (ZMod 2) {quadPart u, quadPart v} := by
      apply mem_span_pair_R4_of_wedge_wedge_eq_zero (quadPart_mem_R4 hu) (quadPart_mem_R4 hv)
        (quadPart_mem_R4 hv') hQC
      rw [← h4_match, wedge_assoc]
      have h0 : (quadPart v').coeff ∅ = 0 :=
        (mem_homogSpace_iff.mp (mulTargetSpace_le_homogSpace 4 (R4_le_T4 (quadPart_mem_R4 hv'))))
          ∅ (by decide)
      rw [wedge_self_eq_zero h0, map_zero]
    -- Align any plane basis `(A, B)` mapped by an involutive `PGL₂` symmetry `φ` to one of the
    -- 3 canonical orbit representatives.
    have hsolve : ∀ (φ : BoolANF (Fin 8) ≃ₐ[ZMod 2] BoolANF (Fin 8)) (A B : BoolANF (Fin 8)),
        (∀ f ∈ affSpace (Fin 8), φ f ∈ affSpace (Fin 8)) →
        (∀ f ∈ R4, φ f ∈ R4) → (∀ f ∈ T4, φ f ∈ T4) → (∀ f, φ (φ f) = f) →
        (∀ f ∈ degLe (Fin 8) 3, φ f ∈ degLe (Fin 8) 3) →
        A ∈ R4 → B ∈ R4 → wedge A B ≠ 0 →
        quadPart u ∈ Submodule.span (ZMod 2) {A, B} →
        quadPart v ∈ Submodule.span (ZMod 2) {A, B} →
        ((φ A = r0 ∧ φ B = r1) ∨ (φ A = r0 ∧ φ B = r1 + rInf) ∨
          (φ A = r0 + r1 ∧ φ B = r0 + rInf)) → False := by
      intro φ A B hφA hφR hφT hφinv hφ3 hA hB hAB huAB hvAB horb
      have hspan_sub : Submodule.span (ZMod 2) {quadPart u, quadPart v} ≤
          Submodule.span (ZMod 2) {A, B} := by
        rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> assumption
      obtain ⟨U, V, hU, hV, hqU, hqV, hUVdiff⟩ :=
        align_factors_GL2 hA hB hAB hu hv huAB hvAB hQC
      obtain ⟨U', V', hU', hV', hqU', hqV', hUV'diff⟩ :=
        align_factors_GL2 hA hB hAB hu' hv' (hspan_sub hQu'_span) (hspan_sub hQv'_span)
          (h4_match ▸ hQC)
      have hW_mem : w0 + (U' * V' + u' * v') + (U * V + u * v) ∈ affSpace (Fin 8) ⊔ R4 :=
        Submodule.add_mem _ (Submodule.add_mem _ hw0 hUV'diff) hUVdiff
      have hEq1 : U' * V' + U * V + (w0 + (U' * V' + u' * v') + (U * V + u * v)) = t := by
        rw [← hsum]
        calc U' * V' + U * V + (w0 + (U' * V' + u' * v') + (U * V + u * v))
            = (U' * V' + U' * V') + (U * V + U * V) + (u' * v' + u * v + w0) := by abel
          _ = u' * v' + u * v + w0 := by rw [add_self, add_self, zero_add, zero_add]
      have hφAR : ∀ {f : BoolANF (Fin 8)}, f ∈ affSpace (Fin 8) ⊔ R4 →
          φ f ∈ affSpace (Fin 8) ⊔ R4 := by
        intro f hf; rcases Submodule.mem_sup.mp hf with ⟨a, ha, r, hr, rfl⟩
        rw [map_add]; exact Submodule.add_mem_sup (hφA a ha) (hφR r hr)
      have hφq : ∀ {f : BoolANF (Fin 8)}, f ∈ affSpace (Fin 8) ⊔ R4 →
          quadPart (φ f) = φ (quadPart f) := fun hf ↦
        quadPart_aut_of_mem_aff_T4 φ hφA hφT (sup_le_sup_left R4_le_T4 _ hf)
      have hEqφ : φ U' * φ V' + φ U * φ V +
          φ (w0 + (U' * V' + u' * v') + (U * V + u * v)) = φ t := by
        simpa [map_add, map_mul] using congr_arg φ hEq1
      have hφtnot : φ t ∉ R4 := fun h ↦ htnotR (by simpa [hφinv] using hφR _ h)
      exact quartic_low_low_canonical (hφAR hU) (hφAR hV) (hφAR hU') (hφAR hV')
        (by rw [hφq hU', hφq hU, hqU', hqU]) (by rw [hφq hV', hφq hV, hqV', hqV])
        (by rw [hφq hU, hφq hV, hqU, hqV]; exact horb)
        (hφT t htT) hφtnot (hφAR hW_mem) hEqφ
    have hw_ne : ∀ {A B : BoolANF (Fin 8)}, A ∈ R4 → B ∈ R4 →
        A ≠ 0 → B ≠ 0 → A ≠ B → wedge A B ≠ 0 := fun hA hB hA0 hB0 hAB hw ↦ by
      rcases (wedge_R4_eq_zero_iff hA hB).mp hw with rfl | rfl | rfl
      · exact hA0 rfl
      · exact hB0 rfl
      · exact hAB rfl
    have hr0_ne0 : r0 ≠ 0 := fun h ↦ absurd (congr_fun (targetForm_injective
      (r0_eq_targetForm.symm.trans (h.trans targetForm_zero.symm))) 0) (by decide)
    have hr1_ne0 : r1 ≠ 0 := fun h ↦ absurd (congr_fun (targetForm_injective
      (r1_eq_targetForm.symm.trans (h.trans targetForm_zero.symm))) 1) (by decide)
    have hrInf_ne0 : rInf ≠ 0 := fun h ↦ absurd (congr_fun (targetForm_injective
      (rInf_eq_targetForm.symm.trans (h.trans targetForm_zero.symm))) 6) (by decide)
    have hr0_ne_r1 : r0 ≠ r1 := fun h ↦ absurd (congr_fun (targetForm_injective
      (r0_eq_targetForm.symm.trans (h.trans r1_eq_targetForm))) 1) (by decide)
    have hr0_ne_rInf : r0 ≠ rInf := fun h ↦ absurd (congr_fun (targetForm_injective
      (r0_eq_targetForm.symm.trans (h.trans rInf_eq_targetForm))) 0) (by decide)
    have hrInf_ne_r1 : rInf ≠ r1 := fun h ↦ absurd (congr_fun (targetForm_injective
      (rInf_eq_targetForm.symm.trans (h.trans r1_eq_targetForm))) 1) (by decide)
    have hsum_ne : ∀ (a b c : Fin 7 → ZMod 2), a + b ≠ c →
      targetForm a + targetForm b ≠ targetForm c :=
      fun a b c hne heq ↦ hne (targetForm_injective ((targetForm_add a b).trans heq))
    rcases R4_plane_cases (quadPart_mem_R4 hu) (quadPart_mem_R4 hv) hQC with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hsolve AlgEquiv.refl r0 r1 (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h)
        (fun _ ↦ rfl) (fun _ h ↦ h) r0_mem_R4 r1_mem_R4
        (hw_ne r0_mem_R4 r1_mem_R4 hr0_ne0 hr1_ne0 hr0_ne_r1) h1 h2 (Or.inl ⟨rfl, rfl⟩)
    · exact hsolve swap1InfAut r0 rInf (fun _ ↦ swap1InfAut_mem_affSpace)
        (fun _ ↦ swap1InfAut_mem_R4) (fun _ ↦ swap1InfAut_mem_T4) swap1InfAut_invol
        (fun _ ↦ swap1InfAut_mem_degLe) r0_mem_R4 rInf_mem_R4
        (hw_ne r0_mem_R4 rInf_mem_R4 hr0_ne0 hrInf_ne0 hr0_ne_rInf) h1 h2
        (Or.inl ⟨swap1InfAut_r0, swap1InfAut_rInf⟩)
    · exact hsolve swap0InfAut rInf r1 (fun _ ↦ swap0InfAut_mem_affSpace)
        (fun _ ↦ swap0InfAut_mem_R4) (fun _ ↦ swap0InfAut_mem_T4) swap0InfAut_invol
        (fun _ ↦ swap0InfAut_mem_degLe) rInf_mem_R4 r1_mem_R4
        (hw_ne rInf_mem_R4 r1_mem_R4 hrInf_ne0 hr1_ne0 hrInf_ne_r1) h1 h2
        (Or.inl ⟨swap0InfAut_rInf, swap0InfAut_r1⟩)
    · exact hsolve AlgEquiv.refl r0 (r1 + rInf) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h)
        (fun _ ↦ rfl) (fun _ h ↦ h) r0_mem_R4 (Submodule.add_mem _ r1_mem_R4 rInf_mem_R4)
        (hw_ne r0_mem_R4 (Submodule.add_mem _ r1_mem_R4 rInf_mem_R4) hr0_ne0
          (by rw [r1_eq_targetForm, rInf_eq_targetForm,
            ← targetForm_zero]; exact hsum_ne _ _ _ (by decide))
          (by rw [r0_eq_targetForm, r1_eq_targetForm,
            rInf_eq_targetForm]; exact (hsum_ne _ _ _ (by decide)).symm))
        h1 h2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact hsolve swap01Aut r1 (r0 + rInf) (fun _ ↦ swap01Aut_mem_affSpace)
        (fun _ ↦ swap01Aut_mem_R4) (fun _ ↦ swap01Aut_mem_T4) swap01Aut_invol
        (fun _ ↦ swap01Aut_mem_degLe) r1_mem_R4 (Submodule.add_mem _ r0_mem_R4 rInf_mem_R4)
        (hw_ne r1_mem_R4 (Submodule.add_mem _ r0_mem_R4 rInf_mem_R4) hr1_ne0
          (by rw [r0_eq_targetForm, rInf_eq_targetForm,
            ← targetForm_zero]; exact hsum_ne _ _ _ (by decide))
          (by rw [r1_eq_targetForm, r0_eq_targetForm,
            rInf_eq_targetForm]; exact (hsum_ne _ _ _ (by decide)).symm))
        h1 h2 (Or.inr (Or.inl ⟨swap01Aut_r1, by rw [map_add, swap01Aut_r0, swap01Aut_rInf]⟩))
    · exact hsolve swap0InfAut rInf (r0 + r1) (fun _ ↦ swap0InfAut_mem_affSpace)
        (fun _ ↦ swap0InfAut_mem_R4) (fun _ ↦ swap0InfAut_mem_T4) swap0InfAut_invol
        (fun _ ↦ swap0InfAut_mem_degLe) rInf_mem_R4 (Submodule.add_mem _ r0_mem_R4 r1_mem_R4)
        (hw_ne rInf_mem_R4 (Submodule.add_mem _ r0_mem_R4 r1_mem_R4) hrInf_ne0
          (by rw [r0_eq_targetForm, r1_eq_targetForm,
            ← targetForm_zero]; exact hsum_ne _ _ _ (by decide))
          (by rw [rInf_eq_targetForm, r0_eq_targetForm,
            r1_eq_targetForm]; exact (hsum_ne _ _ _ (by decide)).symm))
        h1 h2 (Or.inr (Or.inl ⟨swap0InfAut_rInf,
          by rw [map_add, swap0InfAut_r0, swap0InfAut_r1, add_comm]⟩))
    · exact hsolve AlgEquiv.refl (r0 + r1) (r0 + rInf) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h)
        (fun _ ↦ rfl) (fun _ h ↦ h) (Submodule.add_mem _ r0_mem_R4 r1_mem_R4)
        (Submodule.add_mem _ r0_mem_R4 rInf_mem_R4)
        (hw_ne (Submodule.add_mem _ r0_mem_R4 r1_mem_R4) (Submodule.add_mem _ r0_mem_R4 rInf_mem_R4)
          (by rw [r0_eq_targetForm, r1_eq_targetForm,
            ← targetForm_zero]; exact hsum_ne _ _ _ (by decide))
          (by rw [r0_eq_targetForm, rInf_eq_targetForm,
            ← targetForm_zero]; exact hsum_ne _ _ _ (by decide))
          (fun h ↦ by
            have := congr_arg (fun z ↦ z + r0) h
            simp only [add_comm r0, add_assoc, add_self, add_zero] at this
            exact hrInf_ne_r1 this.symm))
        h1 h2 (Or.inr (Or.inr ⟨rfl, rfl⟩))

end QuarticLowLow

/-! ## `g`-using branch of Proposition `prop:quartic` -/

section QuarticGUsing

/-- `Abar6 * Bbar6` expanded as the sum of the nine cross-monomials `{i, j}` with
`i ∈ {0, 1, 2}` and `j ∈ {3, 4, 5}`. -/
private theorem Abar6_mul_Bbar6_eq_sum :
    Abar6 * Bbar6 =
      monomial ({0, 3} : Finset (Fin 6)) + monomial ({0, 4} : Finset (Fin 6)) +
      monomial ({0, 5} : Finset (Fin 6)) + monomial ({1, 3} : Finset (Fin 6)) +
      monomial ({1, 4} : Finset (Fin 6)) + monomial ({1, 5} : Finset (Fin 6)) +
      monomial ({2, 3} : Finset (Fin 6)) + monomial ({2, 4} : Finset (Fin 6)) +
      monomial ({2, 5} : Finset (Fin 6)) := by
  rw [Abar6_eq, Bbar6_eq]
  simp only [add_mul, mul_add, ← monomial_pair_eq_var_mul_var]
  abel

private theorem monomial_mem_homogSpace_fin6 {S : Finset (Fin 6)} {d : ℕ} (h : S.card = d) :
    monomial S ∈ homogSpace (Fin 6) d := by
  rw [mem_homogSpace_iff]; intro T hT
  rw [monomial_coeff, ite_eq_right]; rintro rfl; exact hT h

private theorem Abar6_mul_Bbar6_mem_homogSpace : Abar6 * Bbar6 ∈ homogSpace (Fin 6) 2 := by
  rw [Abar6_mul_Bbar6_eq_sum]
  repeat' apply Submodule.add_mem
  all_goals exact monomial_mem_homogSpace_fin6 (by decide)

/-- Unified degree-3 annihilation for BOTH `𝒫_A` (`μ = 0`) and `𝒫_B` (`μ = 1`):
if `wedge (linForm w) (Abar6 * Bbar6 + μ • (var 2 * var 5)) = 0`, then
`w = w 0 • Abar6Vec + w 3 • Bbar6Vec`. -/
private theorem wedge_linForm_Q6_eq_zero {w : Fin 6 → ZMod 2} {μ : ZMod 2}
    (h : wedge (linForm w) (Abar6 * Bbar6 + μ • (var (2 : Fin 6) * var 5)) = 0) :
    linForm w = w 0 • Abar6 + w 3 • Bbar6 := by
  let Q : BoolANF (Fin 6) := Abar6 * Bbar6 + μ • (var (2 : Fin 6) * var 5)
  have hQ_coeff : ∀ (a b : Fin 6), a ≠ b → ({a, b} : Finset (Fin 6)) ≠ {2, 5} →
      Q.coeff {a, b} = if (a.1 < 3 ∧ 3 ≤ b.1) ∨ (b.1 < 3 ∧ 3 ≤ a.1) then 1 else 0 := by
    intro a b hab hne25
    dsimp only [Q]
    rw [add_coeff, smul_coeff, ← monomial_pair_eq_var_mul_var, monomial_coeff, ite_eq_right hne25,
      mul_zero, add_zero, Abar6_mul_Bbar6_eq_sum]
    simp only [add_coeff, monomial_coeff]
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | exact absurd rfl hne25 | decide
  have htriple : ∀ (i j k : Fin 6), i ≠ j → i ≠ k → j ≠ k →
      ({j, k} : Finset (Fin 6)) ≠ {2, 5} → ({i, k} : Finset (Fin 6)) ≠ {2, 5} →
      ({i, j} : Finset (Fin 6)) ≠ {2, 5} →
      w i * (if (j.1 < 3 ∧ 3 ≤ k.1) ∨ (k.1 < 3 ∧ 3 ≤ j.1) then 1 else 0) +
      w j * (if (i.1 < 3 ∧ 3 ≤ k.1) ∨ (k.1 < 3 ∧ 3 ≤ i.1) then 1 else 0) +
      w k * (if (i.1 < 3 ∧ 3 ≤ j.1) ∨ (j.1 < 3 ∧ 3 ≤ i.1) then 1 else 0) = 0 := by
    intro i j k hij hik hjk h1 h2 h3
    have hc := congr_arg (fun f : BoolANF (Fin 6) ↦ f.coeff {i, j, k}) h
    rw [wedge_linForm_quad_coeff w hij hik hjk, zero_coeff,
      hQ_coeff j k hjk h1, hQ_coeff i k hik h2, hQ_coeff i j hij h3] at hc
    exact hc
  have hzadd : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
  have hw01 : w 0 = w 1 := hzadd _ _ (by
    simpa using htriple 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide))
  have hw02 : w 0 = w 2 := hzadd _ _ (by
    simpa using htriple 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide))
  have hw34 : w 3 = w 4 := hzadd _ _ (by
    simpa using htriple 0 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide))
  have hw35 : w 3 = w 5 := hzadd _ _ (by
    simpa using htriple 0 3 5 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide))
  rw [Abar6_eq_linForm, Bbar6_eq_linForm, ← linForm_smul, ← linForm_smul, ← linForm_add]
  congr 1; funext k
  fin_cases k <;> simp [Abar6Vec_apply, Bbar6Vec_apply, ← hw01, ← hw02, ← hw34, ← hw35]

/-- Unified contradiction for the canonical three-slice configuration (`D = r_0`, `Q = r_0`,
`C = r_1 + μ • r_∞`, `F₂ = E_1 + ε • E_0`), ruling out BOTH `𝒫_A` (`μ = 0`) and `𝒫_B` (`μ = 1`)
simultaneously via the `x₀`- and `y₀`-differences across the three good corners. -/
private theorem quartic_g_using_canonical {u v a c F : BoolANF (Fin 8)} {μ ε : ZMod 2}
    (hu : u ∈ affSpace (Fin 8) ⊔ R4) (hv : v ∈ affSpace (Fin 8) ⊔ R4)
    (ha : a ∈ affSpace (Fin 8) ⊔ R4) (hc : c ∈ affSpace (Fin 8) ⊔ R4)
    (hF : F ∈ affSpace (Fin 8) ⊔ T4)
    (hqu : quadPart u = r0) (hqv : quadPart v = r1 + μ • rInf) (hqc : quadPart c = r0)
    (hqF : quadPart F = E4 1 + ε • E4 0)
    (hUc : (u * v + a) * c = F) (hFc : F * c = F) : False := by
  obtain ⟨x_bad, y_bad, hgood⟩ := three_slice_c_form hF hqF hc hqc hFc
  let x_ok : Bool := !x_bad
  let y_ok : Bool := !y_bad
  have h1_good : (x_ok, y_ok) ≠ (x_bad, y_bad) := by
    cases x_bad <;> cases y_bad <;> decide
  have h2_good : (!x_ok, y_ok) ≠ (x_bad, y_bad) := by
    cases x_bad <;> cases y_bad <;> decide
  have h3_good : (x_ok, !y_ok) ≠ (x_bad, y_bad) := by
    cases x_bad <;> cases y_bad <;> decide
  have hUeqF : ∀ x y : Bool, (x, y) ≠ (x_bad, y_bad) →
      slice0 x y (u * v + a) = slice0 x y F := fun x y hne ↦ by
    have h := congr_arg (slice0 x y) hUc
    rw [map_mul, hgood x y hne, mul_one] at h
    exact h
  -- Decompose `u, v, a, F` into affine + quadratic parts.
  rcases Submodule.mem_sup.mp hu with ⟨au, hau, ru, hru, rfl⟩
  have hru_eq : ru = r0 := by
    rw [map_add, quadPart_eq_zero_of_mem_affSpace hau, zero_add,
      homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 (R4_le_T4 hru))] at hqu
    exact hqu
  subst hru_eq
  rcases Submodule.mem_sup.mp hv with ⟨av, hav, rv, hrv, rfl⟩
  have hrv_eq : rv = r1 + μ • rInf := by
    rw [map_add, quadPart_eq_zero_of_mem_affSpace hav, zero_add,
      homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 (R4_le_T4 hrv))] at hqv
    exact hqv
  subst hrv_eq
  rcases Submodule.mem_sup.mp ha with ⟨aa, haa, ra, hra, rfl⟩
  rcases mem_R4_iff.mp hra with ⟨l0, l1, lInf, rfl⟩
  rcases Submodule.mem_sup.mp hF with ⟨aF, haF, tF, htF, rfl⟩
  have htF_eq : tF = E4 1 + ε • E4 0 := by
    rw [map_add, quadPart_eq_zero_of_mem_affSpace haF, zero_add,
      homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 htF)] at hqF
    exact hqF
  subst htF_eq
  let wu : Fin 6 → ZMod 2 := tailVec au.linVec
  let wv : Fin 6 → ZMod 2 := tailVec av.linVec
  let wa : Fin 6 → ZMod 2 := tailVec aa.linVec
  let wF : Fin 6 → ZMod 2 := tailVec aF.linVec
  let Q6 : BoolANF (Fin 6) := Abar6 * Bbar6 + μ • (var (2 : Fin 6) * var 5)
  let α : Bool → Bool → ZMod 2 := fun x y ↦
    au.coeff ∅ + (if x then au.linVec 0 else 0) + (if y then au.linVec 4 else 0) +
      (if x && y then 1 else 0)
  let β : Bool → Bool → ZMod 2 := fun x y ↦
    av.coeff ∅ + (if x then av.linVec 0 else 0) + (if y then av.linVec 4 else 0) +
      (if x && y then 1 else 0)
  let η : Bool → Bool → ZMod 2 := fun x y ↦
    aa.coeff ∅ + (if x then aa.linVec 0 else 0) + (if y then aa.linVec 4 else 0) +
      l0 * (if x && y then 1 else 0) + l1 * (if x && y then 1 else 0)
  have hsu : ∀ x y : Bool, slice0 x y (au + r0) = α x y • (1 : BoolANF (Fin 6)) + linForm wu := by
    intro x y
    rw [map_add, slice0_mem_affSpace x y hau, slice0_r0]
    dsimp only [α, wu]
    cases x <;> cases y <;> first | (simp [add_smul]; done) | (simp [add_smul]; abel)
  have hsv : ∀ x y : Bool, slice0 x y (av + (r1 + μ • rInf)) =
      β x y • (1 : BoolANF (Fin 6)) + linForm wv +
      (if x then Bbar6 else 0) + (if y then Abar6 else 0) + Q6 := by
    intro x y
    rw [map_add, map_add, map_smul, slice0_mem_affSpace x y hav, slice0_r1, slice0_rInf]
    dsimp only [β, wv, Q6]
    cases x <;> cases y <;> first | (simp [add_smul]; done) | (simp [add_smul]; abel)
  have hsa : ∀ x y : Bool, slice0 x y (aa + (l0 • r0 + l1 • r1 + lInf • rInf)) =
      η x y • (1 : BoolANF (Fin 6)) + linForm wa +
      l1 • ((if x then Bbar6 else 0) + (if y then Abar6 else 0)) +
      l1 • (Abar6 * Bbar6) + lInf • (var (2 : Fin 6) * var 5) := by
    intro x y
    rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, slice0_mem_affSpace x y haa,
      slice0_r0, slice0_r1, slice0_rInf]
    dsimp only [η, wa]
    cases x <;> cases y <;>
      first | (simp [add_smul, smul_add]; done) | (simp [add_smul, smul_add]; abel)
  have hsF : ∀ x y : Bool, slice0 x y (aF + (E4 1 + ε • E4 0)) =
      (aF.coeff ∅ + (if x then aF.linVec 0 else 0) + (if y then aF.linVec 4 else 0) +
        ε * (if x && y then 1 else 0)) • (1 : BoolANF (Fin 6)) + linForm wF +
      (if x then var (3 : Fin 6) else 0) + (if y then var 0 else 0) := by
    intro x y
    rw [map_add, map_add, map_smul, slice0_mem_affSpace x y haF, slice0_E4_1, ← r0_eq_E4_zero,
      slice0_r0]
    dsimp only [wF]
    cases x <;> cases y <;> first | (simp [add_smul]; done) | (simp [add_smul]; abel)
  -- Step 1: Degree 3 of `slice0 x_ok y_ok U = slice0 x_ok y_ok F` gives `linForm wu = p•Abar6 +
  -- q•Bbar6`.
  have hwu_span : linForm wu = wu 0 • Abar6 + wu 3 • Bbar6 := by
    apply wedge_linForm_Q6_eq_zero (μ := μ)
    have heq := congr_arg (homogPart 3) (hUeqF x_ok y_ok h1_good)
    have hlow3 : ∀ f ∈ degLe (Fin 6) 2, homogPart 3 f = 0 := fun f hf ↦ by
      ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
      intro h3; exact (mem_degLe_iff.mp hf) S (by omega)
    have hF_deg2 : slice0 x_ok y_ok (aF + (E4 1 + ε • E4 0)) ∈ degLe (Fin 6) 2 := by
      rw [hsF]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (degLe_mono (by omega) one_mem_affSpace))
        (degLe_mono (by omega) (linForm_mem_affSpace _))) ?_) ?_
      · split_ifs
        · exact degLe_mono (by omega) (var_mem_affSpace _)
        · exact Submodule.zero_mem _
      · split_ifs
        · exact degLe_mono (by omega) (var_mem_affSpace _)
        · exact Submodule.zero_mem _
    have hQ6_hom : Q6 ∈ homogSpace (Fin 6) 2 :=
      Submodule.add_mem _ Abar6_mul_Bbar6_mem_homogSpace
        (Submodule.smul_mem _ _ (by
          rw [← monomial_pair_eq_var_mul_var]; exact monomial_mem_homogSpace_fin6 (by decide)))
    have ha_deg2 : slice0 x_ok y_ok (aa + (l0 • r0 + l1 • r1 + lInf • rInf)) ∈ degLe (Fin 6) 2 := by
      rw [hsa]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (degLe_mono (by omega) one_mem_affSpace))
        (degLe_mono (by omega) (linForm_mem_affSpace _)))
        (Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ ?_)))
        (Submodule.smul_mem _ _ (homogSpace_le_degLe 2 Abar6_mul_Bbar6_mem_homogSpace)))
        (Submodule.smul_mem _ _ (homogSpace_le_degLe 2
          (by rw [← monomial_pair_eq_var_mul_var]
              exact monomial_mem_homogSpace_fin6 (by decide))))
      · split_ifs
        · exact degLe_mono (by omega) (Bbar6_eq_linForm ▸ linForm_mem_affSpace _)
        · exact Submodule.zero_mem _
      · split_ifs
        · exact degLe_mono (by omega) (Abar6_eq_linForm ▸ linForm_mem_affSpace _)
        · exact Submodule.zero_mem _
    have hu_deg1 : slice0 x_ok y_ok (au + r0) ∈ degLe (Fin 6) 1 := by
      rw [hsu]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ one_mem_affSpace) (linForm_mem_affSpace _)
    have hv_aff : β x_ok y_ok • (1 : BoolANF (Fin 6)) + linForm wv +
        (if x_ok then Bbar6 else 0) + (if y_ok then Abar6 else 0) ∈ affSpace (Fin 6) := by
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ one_mem_affSpace) (linForm_mem_affSpace _)) ?_) ?_
      · split_ifs
        · exact Bbar6_eq_linForm ▸ linForm_mem_affSpace _
        · exact Submodule.zero_mem _
      · split_ifs
        · exact Abar6_eq_linForm ▸ linForm_mem_affSpace _
        · exact Submodule.zero_mem _
    have hv_deg2 : slice0 x_ok y_ok (av + (r1 + μ • rInf)) ∈ degLe (Fin 6) 2 := by
      rw [hsv]
      exact Submodule.add_mem _ (degLe_mono (by omega) hv_aff) (homogSpace_le_degLe 2 hQ6_hom)
    rw [map_add, map_mul, map_add, hlow3 _ ha_deg2, add_zero, hlow3 _ hF_deg2,
      homogPart_mul_top (p := 1) (q := 2) hu_deg1 hv_deg2] at heq
    have h1u : homogPart 1 (slice0 x_ok y_ok (au + r0)) = linForm wu := by
      rw [hsu, map_add, map_smul, homogPart_eq_self_of_mem (linForm_mem_linSpace _)]
      have h10 : homogPart 1 (1 : BoolANF (Fin 6)) = 0 := by
        ext S; simp only [homogPart_coeff, one_coeff, zero_coeff, ite_eq_right_iff]
        intro h1 he; subst he; simp at h1
      rw [h10, smul_zero, zero_add]
    have h2v : homogPart 2 (slice0 x_ok y_ok (av + (r1 + μ • rInf))) = Q6 := by
      rw [hsv, map_add, quadPart_eq_zero_of_mem_affSpace hv_aff, zero_add,
        homogPart_eq_self_of_mem hQ6_hom]
    rwa [h1u, h2v] at heq
  -- Step 2: Functional `φ₀₁ f := f.coeff {0} + f.coeff {1}` and `φ₃₄ f := f.coeff {3} + f.coeff
  -- {4}`
  -- annihilate `1`, `Abar6`, `Bbar6`, `Abar6 * Bbar6`, and `var 2 * var 5`.
  have hvanish_01_34 : ∀ f : BoolANF (Fin 6),
      (f = 1 ∨ f = Abar6 ∨ f = Bbar6 ∨ f = Abar6 * Bbar6 ∨ f = var (2 : Fin 6) * var 5) →
      f.coeff {0} + f.coeff {1} = 0 ∧ f.coeff {3} + f.coeff {4} = 0 := by
    rintro f (rfl | rfl | rfl | rfl | rfl)
    · simp [one_coeff]
    · simp only [Abar6_eq_linForm, linForm_coeff_singleton, Abar6Vec_apply]; decide
    · simp only [Bbar6_eq_linForm, linForm_coeff_singleton, Bbar6Vec_apply]; decide
    · rw [Abar6_mul_Bbar6_eq_sum]
      simp only [add_coeff, monomial_coeff]; decide
    · rw [← monomial_pair_eq_var_mul_var]
      simp only [monomial_coeff]; decide
  have hAbar_sq : Abar6 * Abar6 = Abar6 := mul_self _
  have hBbar_sq : Bbar6 * Bbar6 = Bbar6 := mul_self _
  -- Evaluate `φ₀₁` and `φ₃₄` on `Δ_x U = Δ_x F` and `Δ_y U = Δ_y F`!
  let δx : ZMod 2 := α (!x_ok) y_ok + α x_ok y_ok
  let δy : ZMod 2 := α x_ok (!y_ok) + α x_ok y_ok
  let γx : ZMod 2 := β (!x_ok) y_ok + β x_ok y_ok
  let γy : ZMod 2 := β x_ok (!y_ok) + β x_ok y_ok
  let ζx : ZMod 2 := η (!x_ok) y_ok + η x_ok y_ok
  let ζy : ZMod 2 := η x_ok (!y_ok) + η x_ok y_ok
  have hbool_xor : ∀ (b : Bool) (X : BoolANF (Fin 6)),
      (if !b then X else 0) + (if b then X else 0) = X := fun b X ↦ by
    cases b <;> simp
  have hcancel : ∀ A B C : BoolANF (Fin 6), (A + C) + (B + C) = A + B := fun A B C ↦ by
    calc (A + C) + (B + C) = (A + B) + (C + C) := by abel
      _ = A + B := by rw [add_self, add_zero]
  have hpair_diff : ∀ (s₁ s₂ : ZMod 2) (b : Bool) (X E : BoolANF (Fin 6)),
      (s₁ • (1 : BoolANF (Fin 6)) + (if !b then X else 0) + E) +
      (s₂ • (1 : BoolANF (Fin 6)) + (if b then X else 0) + E) =
      (s₁ + s₂) • (1 : BoolANF (Fin 6)) + X := fun s₁ s₂ b X E ↦ by
    rw [hcancel]
    calc s₁ • (1 : BoolANF (Fin 6)) + (if !b then X else 0) +
          (s₂ • (1 : BoolANF (Fin 6)) + (if b then X else 0))
        = (s₁ • (1 : BoolANF (Fin 6)) + s₂ • 1) +
          ((if !b then X else 0) + (if b then X else 0)) := by abel
      _ = (s₁ + s₂) • (1 : BoolANF (Fin 6)) + X := by rw [← add_smul, hbool_xor]
  have hsmul_ite : ∀ (b : Bool) (X : BoolANF (Fin 6)),
      l1 • (if b then X else 0) = if b then l1 • X else 0 := fun b X ↦ by cases b <;> simp
  have hsplit_uv : ∀ u₁ u₀ v₁ v₀ a₁ a₀ : BoolANF (Fin 6),
      (u₁ * v₁ + a₁) + (u₀ * v₀ + a₀) = (u₁ + u₀) * v₁ + u₀ * (v₁ + v₀) + (a₁ + a₀) := by
    intro u₁ u₀ v₁ v₀ a₁ a₀
    have hchar : (2 : BoolANF (Fin 6)) = 0 := by rw [← one_add_one_eq_two]; exact add_self 1
    ring_nf; simp [hchar]
  have hif_smul : ∀ (b : Bool) (X : BoolANF (Fin 6)),
      (if b then X else 0) = (if b then (1 : ZMod 2) else 0) • X := fun b X ↦ by cases b <;> simp
  have hDx_U : slice0 (!x_ok) y_ok ((au + r0) * (av + (r1 + μ • rInf)) +
        (aa + (l0 • r0 + l1 • r1 + lInf • rInf))) +
      slice0 x_ok y_ok ((au + r0) * (av + (r1 + μ • rInf)) +
        (aa + (l0 • r0 + l1 • r1 + lInf • rInf))) =
      δx • linForm wv +
      (δx * β (!x_ok) y_ok + α x_ok y_ok * γx + ζx) • (1 : BoolANF (Fin 6)) +
      (δx * (if y_ok then 1 else 0) + wu 0 * γx) • Abar6 +
      (δx * (if !x_ok then 1 else 0) + α x_ok y_ok + wu 3 * γx + wu 3 + l1) • Bbar6 +
      (δx + wu 0) • (Abar6 * Bbar6) + (δx * μ) • (var (2 : Fin 6) * var 5) := by
    set u1 := slice0 (!x_ok) y_ok (au + r0); set u0 := slice0 x_ok y_ok (au + r0)
    set v1 := slice0 (!x_ok) y_ok (av + (r1 + μ • rInf))
    set v0 := slice0 x_ok y_ok (av + (r1 + μ • rInf))
    set a1 := slice0 (!x_ok) y_ok (aa + (l0 • r0 + l1 • r1 + lInf • rInf))
    set a0 := slice0 x_ok y_ok (aa + (l0 • r0 + l1 • r1 + lInf • rInf))
    have hL1 : slice0 (!x_ok) y_ok ((au + r0) * (av + (r1 + μ • rInf)) +
        (aa + (l0 • r0 + l1 • r1 + lInf • rInf))) = u1 * v1 + a1 := by rw [map_add, map_mul]
    have hL0 : slice0 x_ok y_ok ((au + r0) * (av + (r1 + μ • rInf)) +
        (aa + (l0 • r0 + l1 • r1 + lInf • rInf))) = u0 * v0 + a0 := by rw [map_add, map_mul]
    rw [hL1, hL0, hsplit_uv]
    have hu_diff : u1 + u0 = δx • (1 : BoolANF (Fin 6)) := by
      dsimp only [u1, u0, δx]; rw [hsu, hsu, hcancel, ← add_smul]
    have hv_diff : v1 + v0 = γx • (1 : BoolANF (Fin 6)) + Bbar6 := by
      dsimp only [v1, v0, γx]; rw [hsv, hsv]
      refine Eq.trans ?_ (hpair_diff (β (!x_ok) y_ok) (β x_ok y_ok) x_ok Bbar6
        (linForm wv + (if y_ok then Abar6 else 0) + Q6))
      abel
    have ha_diff : a1 + a0 = ζx • (1 : BoolANF (Fin 6)) + l1 • Bbar6 := by
      dsimp only [a1, a0, ζx]; rw [hsa, hsa]; simp only [smul_add, hsmul_ite]
      refine Eq.trans ?_ (hpair_diff (η (!x_ok) y_ok) (η x_ok y_ok) x_ok (l1 • Bbar6)
        (linForm wa + (if y_ok then l1 • Abar6 else 0) + l1 • (Abar6 * Bbar6) +
          lInf • (var (2 : Fin 6) * var 5)))
      abel
    rw [hu_diff, hv_diff, ha_diff]
    dsimp only [u0, v1]; rw [hsu, hsv, hwu_span]; dsimp only [Q6]
    rw [hif_smul y_ok Abar6, hif_smul (!x_ok) Bbar6]
    generalize linForm wv = W; generalize Abar6 = A; generalize hB : Bbar6 = B
    generalize var (2 : Fin 6) * var 5 = V; rw [hB] at hBbar_sq
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hBbar_sq,
      smul_add, add_smul, smul_smul]
    rw [mul_comm (β (!x_ok) y_ok) δx, mul_comm (if y_ok then (1 : ZMod 2) else 0) δx,
      mul_comm (if !x_ok then (1 : ZMod 2) else 0) δx, mul_comm μ δx,
      mul_comm γx (α x_ok y_ok), mul_comm γx (wu 0), mul_comm γx (wu 3)]
    abel
  have hDy_U : slice0 x_ok (!y_ok) ((au + r0) * (av + (r1 + μ • rInf)) +
        (aa + (l0 • r0 + l1 • r1 + lInf • rInf))) +
      slice0 x_ok y_ok ((au + r0) * (av + (r1 + μ • rInf)) +
        (aa + (l0 • r0 + l1 • r1 + lInf • rInf))) =
      δy • linForm wv +
      (δy * β x_ok (!y_ok) + α x_ok y_ok * γy + ζy) • (1 : BoolANF (Fin 6)) +
      (δy * (if !y_ok then 1 else 0) + α x_ok y_ok + wu 0 * γy + wu 0 + l1) • Abar6 +
      (δy * (if x_ok then 1 else 0) + wu 3 * γy) • Bbar6 +
      (δy + wu 3) • (Abar6 * Bbar6) + (δy * μ) • (var (2 : Fin 6) * var 5) := by
    set u2 := slice0 x_ok (!y_ok) (au + r0); set u0 := slice0 x_ok y_ok (au + r0)
    set v2 := slice0 x_ok (!y_ok) (av + (r1 + μ • rInf))
    set v0 := slice0 x_ok y_ok (av + (r1 + μ • rInf))
    set a2 := slice0 x_ok (!y_ok) (aa + (l0 • r0 + l1 • r1 + lInf • rInf))
    set a0 := slice0 x_ok y_ok (aa + (l0 • r0 + l1 • r1 + lInf • rInf))
    have hL2 : slice0 x_ok (!y_ok) ((au + r0) * (av + (r1 + μ • rInf)) +
        (aa + (l0 • r0 + l1 • r1 + lInf • rInf))) = u2 * v2 + a2 := by rw [map_add, map_mul]
    have hL0 : slice0 x_ok y_ok ((au + r0) * (av + (r1 + μ • rInf)) +
        (aa + (l0 • r0 + l1 • r1 + lInf • rInf))) = u0 * v0 + a0 := by rw [map_add, map_mul]
    rw [hL2, hL0, hsplit_uv]
    have hu_diff : u2 + u0 = δy • (1 : BoolANF (Fin 6)) := by
      dsimp only [u2, u0, δy]; rw [hsu, hsu, hcancel, ← add_smul]
    have hv_diff : v2 + v0 = γy • (1 : BoolANF (Fin 6)) + Abar6 := by
      dsimp only [v2, v0, γy]; rw [hsv, hsv]
      refine Eq.trans ?_ (hpair_diff (β x_ok (!y_ok)) (β x_ok y_ok) y_ok Abar6
        (linForm wv + (if x_ok then Bbar6 else 0) + Q6))
      abel
    have ha_diff : a2 + a0 = ζy • (1 : BoolANF (Fin 6)) + l1 • Abar6 := by
      dsimp only [a2, a0, ζy]; rw [hsa, hsa]; simp only [smul_add, hsmul_ite]
      refine Eq.trans ?_ (hpair_diff (η x_ok (!y_ok)) (η x_ok y_ok) y_ok (l1 • Abar6)
        (linForm wa + (if x_ok then l1 • Bbar6 else 0) + l1 • (Abar6 * Bbar6) +
          lInf • (var (2 : Fin 6) * var 5)))
      abel
    rw [hu_diff, hv_diff, ha_diff]
    dsimp only [u0, v2]; rw [hsu, hsv, hwu_span]; dsimp only [Q6]
    rw [hif_smul (!y_ok) Abar6, hif_smul x_ok Bbar6]
    generalize linForm wv = W; generalize hA : Abar6 = A; generalize Bbar6 = B
    generalize var (2 : Fin 6) * var 5 = V; rw [hA] at hAbar_sq
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hAbar_sq,
      mul_comm B A, smul_add, add_smul, smul_smul]
    rw [mul_comm (β x_ok (!y_ok)) δy, mul_comm (if !y_ok then (1 : ZMod 2) else 0) δy,
      mul_comm (if x_ok then (1 : ZMod 2) else 0) δy, mul_comm μ δy,
      mul_comm γy (α x_ok y_ok), mul_comm γy (wu 0), mul_comm γy (wu 3)]
    abel
  let fF : Bool → Bool → ZMod 2 := fun x y ↦
    aF.coeff ∅ + (if x then aF.linVec 0 else 0) + (if y then aF.linVec 4 else 0) +
      ε * (if x && y then 1 else 0)
  have hDx_F : ∃ c : ZMod 2,
      slice0 (!x_ok) y_ok (aF + (E4 1 + ε • E4 0)) + slice0 x_ok y_ok (aF + (E4 1 + ε • E4 0)) =
        c • (1 : BoolANF (Fin 6)) + var (3 : Fin 6) := by
    rw [hsF, hsF]
    refine ⟨fF (!x_ok) y_ok + fF x_ok y_ok, ?_⟩
    refine Eq.trans ?_ (hpair_diff (fF (!x_ok) y_ok) (fF x_ok y_ok) x_ok (var (3 : Fin 6))
      (linForm wF + (if y_ok then var (0 : Fin 6) else 0)))
    abel
  have hDy_F : ∃ c : ZMod 2,
      slice0 x_ok (!y_ok) (aF + (E4 1 + ε • E4 0)) + slice0 x_ok y_ok (aF + (E4 1 + ε • E4 0)) =
        c • (1 : BoolANF (Fin 6)) + var (0 : Fin 6) := by
    rw [hsF, hsF]
    refine ⟨fF x_ok (!y_ok) + fF x_ok y_ok, ?_⟩
    refine Eq.trans ?_ (hpair_diff (fF x_ok (!y_ok)) (fF x_ok y_ok) y_ok (var (0 : Fin 6))
      (linForm wF + (if x_ok then var (3 : Fin 6) else 0)))
    abel
  -- Extract the 3 equations: `δx * (wv 3 + wv 4) = 1`, `δx * (wv 0 + wv 1) = 0`, `δy * (wv 0 + wv
  -- 1) = 1`.
  obtain ⟨cx, hcx⟩ := hDx_F
  obtain ⟨cy, hcy⟩ := hDy_F
  have hEq_x : slice0 (!x_ok) y_ok ((au + r0) * (av + (r1 + μ • rInf)) +
        (aa + (l0 • r0 + l1 • r1 + lInf • rInf))) +
      slice0 x_ok y_ok ((au + r0) * (av + (r1 + μ • rInf)) +
        (aa + (l0 • r0 + l1 • r1 + lInf • rInf))) =
      cx • (1 : BoolANF (Fin 6)) + var (3 : Fin 6) := by
    rw [hUeqF (!x_ok) y_ok h2_good, hUeqF x_ok y_ok h1_good, hcx]
  have hEq_y : slice0 x_ok (!y_ok) ((au + r0) * (av + (r1 + μ • rInf)) +
        (aa + (l0 • r0 + l1 • r1 + lInf • rInf))) +
      slice0 x_ok y_ok ((au + r0) * (av + (r1 + μ • rInf)) +
        (aa + (l0 • r0 + l1 • r1 + lInf • rInf))) =
      cy • (1 : BoolANF (Fin 6)) + var (0 : Fin 6) := by
    rw [hUeqF x_ok (!y_ok) h3_good, hUeqF x_ok y_ok h1_good, hcy]
  rw [hDx_U] at hEq_x
  rw [hDy_U] at hEq_y
  have hcomb : ∀ (d w0 w1 c1 x0 x1 c2 y0 y1 c3 z0 z1 c4 u0 u1 c5 v0 v1 : ZMod 2),
      x0 + x1 = 0 → y0 + y1 = 0 → z0 + z1 = 0 → u0 + u1 = 0 → v0 + v1 = 0 →
      (d * w0 + c1 * x0 + c2 * y0 + c3 * z0 + c4 * u0 + c5 * v0) +
      (d * w1 + c1 * x1 + c2 * y1 + c3 * z1 + c4 * u1 + c5 * v1) = d * (w0 + w1) := by
    intro d w0 w1 c1 x0 x1 c2 y0 y1 c3 z0 z1 c4 u0 u1 c5 v0 v1 h1 h2 h3 h4 h5
    have heq : (d * w0 + c1 * x0 + c2 * y0 + c3 * z0 + c4 * u0 + c5 * v0) +
        (d * w1 + c1 * x1 + c2 * y1 + c3 * z1 + c4 * u1 + c5 * v1) =
        d * (w0 + w1) + c1 * (x0 + x1) + c2 * (y0 + y1) + c3 * (z0 + z1) +
        c4 * (u0 + u1) + c5 * (v0 + v1) := by ring
    rw [heq, h1, h2, h3, h4, h5]; simp
  have hlin_sum : ∀ {d c1 c2 c3 c4 c5 : ZMod 2} {R : BoolANF (Fin 6)},
      d • linForm wv + c1 • (1 : BoolANF (Fin 6)) + c2 • Abar6 + c3 • Bbar6 +
        c4 • (Abar6 * Bbar6) + c5 • (var (2 : Fin 6) * var 5) = R →
      R.coeff {0} + R.coeff {1} = d * (wv 0 + wv 1) ∧
      R.coeff {3} + R.coeff {4} = d * (wv 3 + wv 4) := by
    rintro d c1 c2 c3 c4 c5 R rfl
    have h1 := hvanish_01_34 1 (Or.inl rfl)
    have h2 := hvanish_01_34 Abar6 (Or.inr (Or.inl rfl))
    have h3 := hvanish_01_34 Bbar6 (Or.inr (Or.inr (Or.inl rfl)))
    have h4 := hvanish_01_34 (Abar6 * Bbar6) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have h5 := hvanish_01_34 (var (2 : Fin 6) * var 5) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    constructor <;> simp only [add_coeff, smul_coeff, linForm_coeff_singleton]
    · exact hcomb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1.1 h2.1 h3.1 h4.1 h5.1
    · exact hcomb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1.2 h2.2 h3.2 h4.2 h5.2
  have hx01 : δx * (wv 0 + wv 1) = 0 := by
    have hL := (hlin_sum hEq_x).1
    have hR : (cx • (1 : BoolANF (Fin 6)) + var (3 : Fin 6)).coeff {0} +
        (cx • (1 : BoolANF (Fin 6)) + var (3 : Fin 6)).coeff {1} = 0 := by
      simp [add_coeff, smul_coeff, one_coeff, var_coeff]
    exact hL.symm.trans hR
  have hx34 : δx * (wv 3 + wv 4) = 1 := by
    have hL := (hlin_sum hEq_x).2
    have hR : (cx • (1 : BoolANF (Fin 6)) + var (3 : Fin 6)).coeff {3} +
        (cx • (1 : BoolANF (Fin 6)) + var (3 : Fin 6)).coeff {4} = 1 := by
      simp [add_coeff, smul_coeff, one_coeff, var_coeff]
    exact hL.symm.trans hR
  have hy01 : δy * (wv 0 + wv 1) = 1 := by
    have hL := (hlin_sum hEq_y).1
    have hR : (cy • (1 : BoolANF (Fin 6)) + var (0 : Fin 6)).coeff {0} +
        (cy • (1 : BoolANF (Fin 6)) + var (0 : Fin 6)).coeff {1} = 1 := by
      simp [add_coeff, smul_coeff, one_coeff, var_coeff]
    exact hL.symm.trans hR
  rcases zmod2_eq_zero_or_one δx with h0 | h1
  · rw [h0, zero_mul] at hx34; exact absurd hx34 (by decide)
  · rw [h1, one_mul] at hx01
    rw [hx01, mul_zero] at hy01
    exact absurd hy01 (by decide)

/-- Reduction of any `D = r_0` configuration to the canonical form (via `swap1InfAut` and
`align_factors_GL2`). -/
private theorem quartic_g_using_of_D_eq_r0 {u v a c F : BoolANF (Fin 8)}
    (hu : u ∈ affSpace (Fin 8) ⊔ R4) (hv : v ∈ affSpace (Fin 8) ⊔ R4)
    (ha : a ∈ affSpace (Fin 8) ⊔ R4) (hc : c ∈ affSpace (Fin 8) ⊔ R4)
    (hF : F ∈ affSpace (Fin 8) ⊔ T4)
    (hF2_notR : quadPart F ∉ R4) (hqc : quadPart c = r0)
    (hQC : wedge (quadPart u) (quadPart v) ≠ 0)
    (hr0_span : r0 ∈ Submodule.span (ZMod 2) {quadPart u, quadPart v})
    (hUc : (u * v + a) * c = F) (hFc : F * c = F) : False := by
  have hF2_T4 : quadPart F ∈ T4 := by
    rcases Submodule.mem_sup.mp hF with ⟨af, haf, tf, htf, rfl⟩
    rw [map_add, quadPart_eq_zero_of_mem_affSpace haf, zero_add,
      homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 htf)]
    exact htf
  have hwF2_r0 : wedge (quadPart F) r0 = 0 := by
    have h4 := congr_arg (homogPart 4) hFc
    rw [homogPart_mul_top (p := 2) (q := 2) (mem_degLe_two_of_mem_aff_T4 hF)
      (mem_degLe_two_of_mem_aff_R4 hc), hqc] at h4
    have hF4 : homogPart 4 F = 0 := by
      ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
      intro h4s; exact (mem_degLe_iff.mp (mem_degLe_two_of_mem_aff_T4 hF)) S (by omega)
    exact h4.trans hF4
  have hF2_form : ∃ ε : ZMod 2, quadPart F = E4 1 + ε • E4 0 := by
    rcases wedge_T4_r0_eq_zero hF2_T4 hF2_notR hwF2_r0 with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h, add_comm]⟩
  obtain ⟨ε, hε⟩ := hF2_form
  -- Align `(u, v)` to `(r0, r1 + μ • rInf)` given `quadPart u, quadPart v ∈ span {r0, r1 + μ •
  -- rInf}`.
  have hfrom_aligned : ∀ (U V A C FF : BoolANF (Fin 8)) (μ ε' : ZMod 2),
      U ∈ affSpace (Fin 8) ⊔ R4 → V ∈ affSpace (Fin 8) ⊔ R4 →
      A ∈ affSpace (Fin 8) ⊔ R4 → C ∈ affSpace (Fin 8) ⊔ R4 →
      FF ∈ affSpace (Fin 8) ⊔ T4 →
      quadPart C = r0 → quadPart FF = E4 1 + ε' • E4 0 →
      wedge (quadPart U) (quadPart V) ≠ 0 →
      quadPart U ∈ Submodule.span (ZMod 2) {r0, r1 + μ • rInf} →
      quadPart V ∈ Submodule.span (ZMod 2) {r0, r1 + μ • rInf} →
      (U * V + A) * C = FF → FF * C = FF → False := by
    intro U V A C FF μ ε' hU hV hA hC hFF hqC hqFF hUV hspU hspV hEq1 hEq2
    have hZ_R4 : r1 + μ • rInf ∈ R4 :=
      Submodule.add_mem _ r1_mem_R4 (Submodule.smul_mem _ _ rInf_mem_R4)
    have hne : wedge r0 (r1 + μ • rInf) ≠ 0 := by
      intro hw
      rcases (wedge_R4_eq_zero_iff r0_mem_R4 hZ_R4).mp hw with h | h | h
      · have := congr_fun (targetForm_injective (r0_eq_targetForm.symm.trans
          (h.trans targetForm_zero.symm))) 0
        exact absurd this (by decide)
      · rw [r1_eq_targetForm, rInf_eq_targetForm, ← targetForm_smul, ← targetForm_add,
          ← targetForm_zero] at h
        have := congr_fun (targetForm_injective h) 1
        simp [r1Vec_apply, rInfVec_apply] at this
      · rw [r0_eq_targetForm, r1_eq_targetForm, rInf_eq_targetForm, ← targetForm_smul,
          ← targetForm_add] at h
        have := congr_fun (targetForm_injective h) 1
        simp [r0Vec_apply, r1Vec_apply, rInfVec_apply] at this
    obtain ⟨U', V', hU', hV', hqU', hqV', hdiff⟩ :=
      align_factors_GL2 r0_mem_R4 hZ_R4 hne hU hV hspU hspV hUV
    have hU'V' : U' * V' + (A + (U' * V' + U * V)) = U * V + A := by
      calc U' * V' + (A + (U' * V' + U * V))
          = (U' * V' + U' * V') + (U * V + A) := by abel
        _ = U * V + A := by rw [add_self, zero_add]
    exact quartic_g_using_canonical hU' hV' (Submodule.add_mem _ hA hdiff) hC hFF
      hqU' hqV' hqC hqFF (hU'V'.symm ▸ hEq1) hEq2
  -- Eliminate the 4 planes not containing `r0`, leaving `{r0, r1}`, `{r0, rInf}`, `{r0, r1 +
  -- rInf}`.
  have hr0_not_mem : ∀ {X Y : BoolANF (Fin 8)},
      X ∈ R4 → Y ∈ R4 →
      r0 ∉ Submodule.span (ZMod 2) {X, Y} →
      ¬ (quadPart u ∈ Submodule.span (ZMod 2) {X, Y} ∧
         quadPart v ∈ Submodule.span (ZMod 2) {X, Y}) := by
    intro X Y _ _ hnot ⟨h1, h2⟩
    have hle : Submodule.span (ZMod 2) {quadPart u, quadPart v} ≤
        Submodule.span (ZMod 2) {X, Y} := by
      rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> assumption
    exact hnot (hle hr0_span)
  have hnot_r0_in : ∀ (a b : Fin 7 → ZMod 2),
      (∀ x y : ZMod 2, x • a + y • b ≠ r0Vec) →
      r0 ∉ Submodule.span (ZMod 2) {targetForm a, targetForm b} := by
    intro a b hne hmem
    rw [Submodule.mem_span_pair] at hmem
    obtain ⟨x, y, hxy⟩ := hmem
    rw [← targetForm_smul, ← targetForm_smul, ← targetForm_add, r0_eq_targetForm] at hxy
    exact hne x y (targetForm_injective hxy)
  rcases R4_plane_cases (quadPart_mem_R4 hu) (quadPart_mem_R4 hv) hQC with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- `{r0, r1}` (`μ = 0`)
    exact hfrom_aligned u v a c F 0 ε hu hv ha hc hF hqc hε hQC
      (by simpa using h1) (by simpa using h2) hUc hFc
  · -- `{r0, rInf}`: apply `swap1InfAut` to land in `{r0, r1}`!
    have hφAR : ∀ {f : BoolANF (Fin 8)}, f ∈ affSpace (Fin 8) ⊔ R4 →
        swap1InfAut f ∈ affSpace (Fin 8) ⊔ R4 := fun hf ↦ by
      rcases Submodule.mem_sup.mp hf with ⟨af, haf, rf, hrf, rfl⟩
      rw [map_add]
      exact Submodule.add_mem_sup (swap1InfAut_mem_affSpace haf) (swap1InfAut_mem_R4 hrf)
    have hφAT : swap1InfAut F ∈ affSpace (Fin 8) ⊔ T4 := by
      rcases Submodule.mem_sup.mp hF with ⟨af, haf, tf, htf, rfl⟩
      rw [map_add]
      exact Submodule.add_mem_sup (swap1InfAut_mem_affSpace haf) (swap1InfAut_mem_T4 htf)
    have hφq : ∀ {f : BoolANF (Fin 8)}, f ∈ affSpace (Fin 8) ⊔ R4 →
        quadPart (swap1InfAut f) = swap1InfAut (quadPart f) := fun hf ↦
      quadPart_aut_of_mem_aff_T4 swap1InfAut (fun _ ↦ swap1InfAut_mem_affSpace)
        (fun _ ↦ swap1InfAut_mem_T4) (sup_le_sup_left R4_le_T4 _ hf)
    have hφqF : quadPart (swap1InfAut F) = swap1InfAut (quadPart F) :=
      quadPart_aut_of_mem_aff_T4 swap1InfAut (fun _ ↦ swap1InfAut_mem_affSpace)
        (fun _ ↦ swap1InfAut_mem_T4) hF
    have hφF_notR : quadPart (swap1InfAut F) ∉ R4 := fun h ↦
      hF2_notR (by rw [hφqF] at h; simpa [swap1InfAut_invol] using swap1InfAut_mem_R4 h)
    have hφF_T4 : quadPart (swap1InfAut F) ∈ T4 := by
      rw [hφqF]; exact swap1InfAut_mem_T4 hF2_T4
    have hφwF : wedge (quadPart (swap1InfAut F)) r0 = 0 := by
      rw [hφqF, ← swap1InfAut_r0]
      exact (swap1InfAut_wedge_T4_eq_zero_iff hF2_T4 (R4_le_T4 r0_mem_R4)).mpr hwF2_r0
    obtain ⟨ε', hε'⟩ : ∃ ε' : ZMod 2, quadPart (swap1InfAut F) = E4 1 + ε' • E4 0 := by
      rcases wedge_T4_r0_eq_zero hφF_T4 hφF_notR hφwF with h | h
      · exact ⟨0, by simp [h]⟩
      · exact ⟨1, by simp [h, add_comm]⟩
    have hφUV : wedge (quadPart (swap1InfAut u)) (quadPart (swap1InfAut v)) ≠ 0 := by
      rw [hφq hu, hφq hv]
      intro hw
      exact hQC ((swap1InfAut_wedge_T4_eq_zero_iff (R4_le_T4 (quadPart_mem_R4 hu))
        (R4_le_T4 (quadPart_mem_R4 hv))).mp hw)
    have hφsp : ∀ {f : BoolANF (Fin 8)}, f ∈ Submodule.span (ZMod 2) {r0, rInf} →
        swap1InfAut f ∈ Submodule.span (ZMod 2) {r0, r1} := fun hf ↦ by
      rw [Submodule.mem_span_pair] at hf ⊢
      obtain ⟨x, y, rfl⟩ := hf
      exact ⟨x, y, by rw [map_add, map_smul, map_smul, swap1InfAut_r0, swap1InfAut_rInf]⟩
    exact hfrom_aligned (swap1InfAut u) (swap1InfAut v) (swap1InfAut a) (swap1InfAut c)
      (swap1InfAut F) 0 ε' (hφAR hu) (hφAR hv) (hφAR ha) (hφAR hc) hφAT
      (by rw [hφq hc, hqc, swap1InfAut_r0]) hε' hφUV
      (by rw [hφq hu]; simpa using hφsp h1) (by rw [hφq hv]; simpa using hφsp h2)
      (by simpa [map_add, map_mul] using congr_arg swap1InfAut hUc)
      (by simpa [map_mul] using congr_arg swap1InfAut hFc)
  · -- `{rInf, r1}` does not contain `r0`.
    exfalso
    refine hr0_not_mem rInf_mem_R4 r1_mem_R4 ?_ ⟨h1, h2⟩
    rw [rInf_eq_targetForm, r1_eq_targetForm]
    exact hnot_r0_in rInfVec r1Vec (by decide)
  · -- `{r0, r1 + rInf}` (`μ = 1`)
    exact hfrom_aligned u v a c F 1 ε hu hv ha hc hF hqc hε hQC
      (by simpa using h1) (by simpa using h2) hUc hFc
  · -- `{r1, r0 + rInf}` does not contain `r0`.
    exfalso
    refine hr0_not_mem r1_mem_R4 (Submodule.add_mem _ r0_mem_R4 rInf_mem_R4) ?_ ⟨h1, h2⟩
    simpa [r1_eq_targetForm, r0_eq_targetForm, rInf_eq_targetForm, ← targetForm_add] using
      hnot_r0_in r1Vec (r0Vec + rInfVec) (by decide)
  · -- `{rInf, r0 + r1}` does not contain `r0`.
    exfalso
    refine hr0_not_mem rInf_mem_R4 (Submodule.add_mem _ r0_mem_R4 r1_mem_R4) ?_ ⟨h1, h2⟩
    simpa [rInf_eq_targetForm, r0_eq_targetForm, r1_eq_targetForm, ← targetForm_add] using
      hnot_r0_in rInfVec (r0Vec + r1Vec) (by decide)
  · -- `{r0 + r1, r0 + rInf}` does not contain `r0`.
    exfalso
    refine hr0_not_mem (Submodule.add_mem _ r0_mem_R4 r1_mem_R4)
      (Submodule.add_mem _ r0_mem_R4 rInf_mem_R4) ?_ ⟨h1, h2⟩
    simpa [r0_eq_targetForm, r1_eq_targetForm, rInf_eq_targetForm, ← targetForm_add] using
      hnot_r0_in (r0Vec + r1Vec) (r0Vec + rInfVec) (by decide)

/-- `g`-using branch of **Proposition `prop:quartic`**: if `g = u * v` (`u, v ∈ Aff + R4`) has
`homogPart 4 g ≠ 0`, no gate `p * q` (`p, q ∈ (Aff + R4) + ⟨g⟩`) with at least one factor using
`g` is useful over `(Aff + R4) + ⟨g⟩`. -/
private theorem quartic_g_using_exclusion {u v a b : BoolANF (Fin 8)} {β : ZMod 2}
    (hu : u ∈ affSpace (Fin 8) ⊔ R4) (hv : v ∈ affSpace (Fin 8) ⊔ R4)
    (ha : a ∈ affSpace (Fin 8) ⊔ R4) (hb : b ∈ affSpace (Fin 8) ⊔ R4)
    (h4 : homogPart 4 (u * v) ≠ 0)
    (huse : IsUsefulExt T4 ((affSpace (Fin 8) ⊔ R4) ⊔ Submodule.span (ZMod 2) {u * v})
      ((u * v + a) * (β • (u * v) + b))) : False := by
  let g := u * v
  let V4 := (affSpace (Fin 8) ⊔ R4) ⊔ Submodule.span (ZMod 2) {g}
  have hAff_le : affSpace (Fin 8) ≤ V4 := le_sup_left.trans le_sup_left
  -- Step 1: reduce `β = 1` to `β = 0` via `(g + a) * (g + b) = (g + a) + (g + a) * (a + b)`.
  have hex_c' : ∃ c' ∈ affSpace (Fin 8) ⊔ R4, IsUsefulExt T4 V4 ((g + a) * c') := by
    rcases zmod2_eq_zero_or_one β with rfl | rfl
    · exact ⟨b, hb, by simpa [g, V4] using huse⟩
    · refine ⟨a + b, Submodule.add_mem _ ha hb, ?_⟩
      have hga_V4 : g + a ∈ V4 :=
        Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.subset_span rfl))
          (Submodule.mem_sup_left ha)
      have heq : (g + a) * ((1 : ZMod 2) • g + b) = (g + a) * (a + b) + (g + a) := by
        simp only [one_smul]
        have hchar : (2 : BoolANF (Fin 8)) = 0 := by rw [← one_add_one_eq_two]; exact add_self 1
        have hgg : g * g = g := mul_self g
        have haa : a * a = a := mul_self a
        calc (g + a) * (g + b)
            = g * g + g * b + a * g + a * b := by ring
          _ = g + g * b + a * g + a * b := by rw [hgg]
          _ = (g * a + g * b + a * a + a * b) + (g + a) := by
              rw [haa]; ring_nf; simp [hchar]
          _ = (g + a) * (a + b) + (g + a) := by ring
      rw [heq] at huse
      exact (isUsefulExt_add_mem hAff_le hga_V4).mp huse
  obtain ⟨c', hc', huse'⟩ := hex_c'
  -- Step 2: extract `c ∈ Aff + R4` and `F ∈ Aff + T4` with `quadPart F ∉ R4`, `(g+a)*c = F`, `F*c =
  -- F`.
  obtain ⟨t, htT, htnotV4, w, hwV4, hwt⟩ :=
    (isUsefulExt_iff_exists_target hAff_le ((g + a) * c')).mp huse'
  rcases Submodule.mem_sup.mp hwV4 with ⟨w0, hw0, zg, hzg, rfl⟩
  rw [Submodule.mem_span_singleton] at hzg
  obtain ⟨γ, rfl⟩ := hzg
  let c : BoolANF (Fin 8) := c' + γ • (1 : BoolANF (Fin 8))
  let F : BoolANF (Fin 8) := t + (w0 + γ • a)
  have hc : c ∈ affSpace (Fin 8) ⊔ R4 :=
    Submodule.add_mem _ hc' (Submodule.mem_sup_left (Submodule.smul_mem _ _ one_mem_affSpace))
  have hw0a : w0 + γ • a ∈ affSpace (Fin 8) ⊔ R4 :=
    Submodule.add_mem _ hw0 (Submodule.smul_mem _ _ ha)
  have hF : F ∈ affSpace (Fin 8) ⊔ T4 :=
    Submodule.add_mem _ (Submodule.mem_sup_right htT) (sup_le_sup_left R4_le_T4 _ hw0a)
  have hF2_notR : quadPart F ∉ R4 := by
    intro hmem
    apply htnotV4
    have ht_eq : t = quadPart F + quadPart (w0 + γ • a) := by
      have hq : quadPart F = t + quadPart (w0 + γ • a) := by
        change quadPart (t + (w0 + γ • a)) = _
        rw [map_add, homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 htT)]
      rw [hq, add_assoc, add_self, add_zero]
    rw [ht_eq]
    exact Submodule.mem_sup_left (Submodule.mem_sup_right
      (Submodule.add_mem _ hmem (quadPart_mem_R4 hw0a)))
  have hUc : (g + a) * c = F := by
    dsimp only [c, F]
    rw [mul_add, mul_smul_comm, mul_one, ← hwt]
    have hchar : (2 : BoolANF (Fin 8)) = 0 := by rw [← one_add_one_eq_two]; exact add_self 1
    simp only [smul_add]; ring_nf; simp [hchar]
  have hFc : F * c = F := by
    rw [← hUc, mul_assoc, mul_self]
  have hdeg2_high : ∀ {f : BoolANF (Fin 8)} {d : ℕ}, f ∈ degLe (Fin 8) 2 → 2 < d →
      homogPart d f = 0 := fun hf hd ↦ by
    ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
    intro hS; exact (mem_degLe_iff.mp hf) S (by omega)
  -- Step 3: degree 6 gives `D := quadPart c ∈ span {quadPart u, quadPart v}`.
  have hQC : wedge (quadPart u) (quadPart v) ≠ 0 := by
    have h4eq : homogPart 4 (u * v) = wedge (quadPart u) (quadPart v) :=
      homogPart_mul_top (p := 2) (q := 2) (mem_degLe_two_of_mem_aff_R4 hu)
        (mem_degLe_two_of_mem_aff_R4 hv)
    exact h4eq ▸ h4
  have hU_deg4 : g + a ∈ degLe (Fin 8) 4 :=
    Submodule.add_mem _
      (mul_mem_degLe (mem_degLe_two_of_mem_aff_R4 hu) (mem_degLe_two_of_mem_aff_R4 hv))
      (degLe_mono (by omega) (mem_degLe_two_of_mem_aff_R4 ha))
  have hU4 : homogPart 4 (g + a) = wedge (quadPart u) (quadPart v) := by
    rw [map_add, hdeg2_high (mem_degLe_two_of_mem_aff_R4 ha) (by omega), add_zero]
    exact homogPart_mul_top (p := 2) (q := 2) (mem_degLe_two_of_mem_aff_R4 hu)
      (mem_degLe_two_of_mem_aff_R4 hv)
  have hD_span : quadPart c ∈ Submodule.span (ZMod 2) {quadPart u, quadPart v} := by
    apply mem_span_pair_R4_of_wedge_wedge_eq_zero (quadPart_mem_R4 hu) (quadPart_mem_R4 hv)
      (quadPart_mem_R4 hc) hQC
    have h6 := congr_arg (homogPart 6) hUc
    rw [homogPart_mul_top (p := 4) (q := 2) hU_deg4 (mem_degLe_two_of_mem_aff_R4 hc), hU4] at h6
    exact h6.trans (hdeg2_high (mem_degLe_two_of_mem_aff_T4 hF) (by omega))
  -- Step 4: rule out `quadPart c = 0`.
  have hF2_T4 : quadPart F ∈ T4 := by
    rcases Submodule.mem_sup.mp hF with ⟨af, haf, tf, htf, hFeq⟩
    rw [← hFeq, map_add, quadPart_eq_zero_of_mem_affSpace haf, zero_add,
      homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 htf)]
    exact htf
  have hD_ne0 : quadPart c ≠ 0 := by
    intro hD0
    have hc_aff : c ∈ affSpace (Fin 8) := by
      rcases Submodule.mem_sup.mp hc with ⟨ac, hac, rc, hrc, hceq⟩
      have hrc0 : rc = 0 := by
        rw [← hceq, map_add, quadPart_eq_zero_of_mem_affSpace hac, zero_add,
          homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 (R4_le_T4 hrc))] at hD0
        exact hD0
      rw [← hceq, hrc0, add_zero]; exact hac
    have hc_eq := eq_const_add_linForm_of_mem_affSpace hc_aff
    have hwF_L : wedge (quadPart F) (linForm c.linVec) = 0 := by
      have h3 := congr_arg (homogPart 3) hFc
      rw [homogPart_mul_top (p := 2) (q := 1) (mem_degLe_two_of_mem_aff_T4 hF) hc_aff] at h3
      have hc1 : homogPart 1 c = linForm c.linVec := by
        conv_lhs => rw [hc_eq]
        rw [map_add, map_smul, homogPart_eq_self_of_mem (linForm_mem_linSpace _)]
        have h10 : homogPart 1 (1 : BoolANF (Fin 8)) = 0 := by
          ext S; simp only [homogPart_coeff, one_coeff, zero_coeff, ite_eq_right_iff]
          intro h1 he; subst he; simp at h1
        rw [h10, smul_zero, zero_add]
      rw [hc1] at h3
      exact h3.trans (hdeg2_high (mem_degLe_two_of_mem_aff_T4 hF) (by omega))
    have hL0 : c.linVec = 0 :=
      eq_zero_of_wedge_linForm_eq_zero_of_four_le_altRank
        (mulTargetSpace_le_homogSpace 4 hF2_T4)
        (four_le_altRank_of_mem_T4_not_R4 hF2_T4 hF2_notR)
        (by rw [wedge_comm]; exact hwF_L)
    rw [hL0, linForm_zero, add_zero] at hc_eq
    rcases zmod2_eq_zero_or_one (c.coeff ∅) with h0 | h1
    · rw [h0, zero_smul] at hc_eq
      rw [hc_eq, mul_zero] at hUc
      exact hF2_notR (by rw [← hUc, map_zero]; exact Submodule.zero_mem R4)
    · rw [h1, one_smul] at hc_eq
      rw [hc_eq, mul_one] at hUc
      have h4F := congr_arg (homogPart 4) hUc
      rw [hU4] at h4F
      exact hQC (h4F.trans (hdeg2_high (mem_degLe_two_of_mem_aff_T4 hF) (by omega)))
  -- Step 5: degree 4 of `F * c = F` gives `quadPart c ∈ {r_0, r_1, r_∞}`, then reduce via `S₃`.
  have hwF2_D : wedge (quadPart F) (quadPart c) = 0 := by
    have h4' := congr_arg (homogPart 4) hFc
    rw [homogPart_mul_top (p := 2) (q := 2) (mem_degLe_two_of_mem_aff_T4 hF)
      (mem_degLe_two_of_mem_aff_R4 hc)] at h4'
    exact h4'.trans (hdeg2_high (mem_degLe_two_of_mem_aff_T4 hF) (by omega))
  have htrans : ∀ (φ : BoolANF (Fin 8) ≃ₐ[ZMod 2] BoolANF (Fin 8)),
      (∀ f ∈ affSpace (Fin 8), φ f ∈ affSpace (Fin 8)) →
      (∀ f ∈ R4, φ f ∈ R4) → (∀ f ∈ T4, φ f ∈ T4) → (∀ f, φ (φ f) = f) →
      (∀ a b, a ∈ T4 → b ∈ T4 → (wedge (φ a) (φ b) = 0 ↔ wedge a b = 0)) →
      φ (quadPart c) = r0 → False := by
    intro φ hφA hφR hφT hφinv hφw hφD
    have hφAR : ∀ {f : BoolANF (Fin 8)}, f ∈ affSpace (Fin 8) ⊔ R4 →
        φ f ∈ affSpace (Fin 8) ⊔ R4 := fun hf ↦ by
      rcases Submodule.mem_sup.mp hf with ⟨af, haf, rf, hrf, rfl⟩
      rw [map_add]; exact Submodule.add_mem_sup (hφA af haf) (hφR rf hrf)
    have hφAT : φ F ∈ affSpace (Fin 8) ⊔ T4 := by
      rcases Submodule.mem_sup.mp hF with ⟨af, haf, tf, htf, hFeq⟩
      rw [← hFeq, map_add]; exact Submodule.add_mem_sup (hφA af haf) (hφT tf htf)
    have hφq : ∀ {f : BoolANF (Fin 8)}, f ∈ affSpace (Fin 8) ⊔ R4 →
        quadPart (φ f) = φ (quadPart f) := fun hf ↦
      quadPart_aut_of_mem_aff_T4 φ hφA hφT (sup_le_sup_left R4_le_T4 _ hf)
    have hφqF : quadPart (φ F) = φ (quadPart F) :=
      quadPart_aut_of_mem_aff_T4 φ hφA hφT hF
    have hφFnot : quadPart (φ F) ∉ R4 := fun h ↦
      hF2_notR (by rw [hφqF] at h; simpa [hφinv] using hφR _ h)
    have hφQC : wedge (quadPart (φ u)) (quadPart (φ v)) ≠ 0 := by
      rw [hφq hu, hφq hv]
      intro hw
      exact hQC ((hφw _ _ (R4_le_T4 (quadPart_mem_R4 hu)) (R4_le_T4 (quadPart_mem_R4 hv))).mp hw)
    have hφr0 : r0 ∈ Submodule.span (ZMod 2) {quadPart (φ u), quadPart (φ v)} := by
      rw [hφq hu, hφq hv, ← hφD]
      rw [Submodule.mem_span_pair] at hD_span ⊢
      obtain ⟨x, y, hxy⟩ := hD_span
      exact ⟨x, y, by rw [← map_smul φ, ← map_smul φ, ← map_add φ, hxy]⟩
    exact quartic_g_using_of_D_eq_r0 (hφAR hu) (hφAR hv) (hφAR ha) (hφAR hc) hφAT
      hφFnot (by rw [hφq hc, hφD]) hφQC hφr0
      (by simpa [g, map_add, map_mul] using congr_arg φ hUc)
      (by simpa [map_mul] using congr_arg φ hFc)
  rcases wedge_T4_R4_eq_zero hF2_T4 hF2_notR (quadPart_mem_R4 hc) hD_ne0 hwF2_D with
    hD | hD | hD
  · exact quartic_g_using_of_D_eq_r0 hu hv ha hc hF hF2_notR hD hQC (hD ▸ hD_span) hUc hFc
  · exact htrans swap01Aut (fun _ ↦ swap01Aut_mem_affSpace) (fun _ ↦ swap01Aut_mem_R4)
      (fun _ ↦ swap01Aut_mem_T4) swap01Aut_invol (fun _ _ ↦ swap01Aut_wedge_T4_eq_zero_iff)
      (by rw [hD, swap01Aut_r1])
  · exact htrans swap0InfAut (fun _ ↦ swap0InfAut_mem_affSpace) (fun _ ↦ swap0InfAut_mem_R4)
      (fun _ ↦ swap0InfAut_mem_T4) swap0InfAut_invol (fun _ _ ↦ swap0InfAut_wedge_T4_eq_zero_iff)
      (by rw [hD, swap0InfAut_rInf])

end QuarticGUsing

/-! ## Proposition `prop:quartic`: Quartic exclusion -/

/-- **Proposition `prop:quartic`** (*quartic exclusion*):
if a seed `g = u * v` (`u, v ∈ Aff + R4`) admits at least one useful extension gate `p * q`
with `p, q ∈ (Aff + R4) + ⟨g⟩`, then its quartic homogeneous part vanishes: `homogPart 4 g = 0`. -/
theorem quartic_exclusion {u v p q : BoolANF (Fin 8)}
    (hu : u ∈ affSpace (Fin 8) ⊔ R4) (hv : v ∈ affSpace (Fin 8) ⊔ R4)
    (hp : p ∈ (affSpace (Fin 8) ⊔ R4) ⊔ Submodule.span (ZMod 2) {u * v})
    (hq : q ∈ (affSpace (Fin 8) ⊔ R4) ⊔ Submodule.span (ZMod 2) {u * v})
    (huse : IsUsefulExt T4 ((affSpace (Fin 8) ⊔ R4) ⊔ Submodule.span (ZMod 2) {u * v}) (p * q)) :
    homogPart 4 (u * v) = 0 := by
  by_contra h4
  rcases Submodule.mem_sup.mp hp with ⟨a, ha, zp, hzp, rfl⟩
  rw [Submodule.mem_span_singleton] at hzp
  obtain ⟨α, rfl⟩ := hzp
  rcases Submodule.mem_sup.mp hq with ⟨b, hb, zq, hzq, rfl⟩
  rw [Submodule.mem_span_singleton] at hzq
  obtain ⟨β, rfl⟩ := hzq
  rcases zmod2_eq_zero_or_one α with rfl | rfl
  · rcases zmod2_eq_zero_or_one β with rfl | rfl
    · simp only [zero_smul, add_zero] at huse
      exact quartic_low_low_exclusion hu hv ha hb h4 huse
    · rw [zero_smul, add_zero, one_smul, add_comm b, mul_comm a] at huse
      exact quartic_g_using_exclusion (β := 0) hu hv hb ha h4 (by simpa using huse)
  · rw [one_smul, add_comm a, add_comm b] at huse
    exact quartic_g_using_exclusion (β := β) hu hv ha hb h4 huse

end Papers.arxiv_2608_30238

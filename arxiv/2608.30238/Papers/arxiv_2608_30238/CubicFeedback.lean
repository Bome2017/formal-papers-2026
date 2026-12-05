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

public import Papers.arxiv_2608_30238.CubicAnnihilators
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Annihilator Dichotomy, Exclusion of Seed-Using Gate Five, and First-Jet Forcing (Section 7.2–7.4)

Formalizes the second half of Section 7:

* **Lemma `lem:anndichotomy`** (`annihilator_dichotomy`): any nonzero cubic seed `h = M ∧ G`
  (`G ∈ R4 \ {0}`) whose target annihilator meets `T4 \ R4` is anchored at a single rational place
  with `dim (targetAnn h) ∈ {2, 3}`.
* Anchored seed representative **`eq:seedrep`** (`exists_anchored_seed_rep`).
* **Proposition `prop:nogfirst`** (`no_seed_using_first_feedback`): no useful gate five can use
  the seed `g`.
* **Proposition `prop:firstjet`** (`first_low_low_feedback`): a useful gate five forces, after a
  `PGL₂(𝔽₂)` rational-place symmetry, `h = M ∧ r_0` with `M ∈ K_0 \ P_0` and state
  `V_5 = Aff + S_4 + ⟨g⟩`.
-/

public section

namespace Papers.arxiv_2608_30238

open Finset BoolANF
open scoped Matrix

/-! ## Linear-automorphism wedge equivariance and Lemma `lem:anndichotomy` -/

section AnnihilatorDichotomy

/-- A linear automorphism `linAut e` maps every linear form `linForm v` to a linear form
`linForm w`. -/
theorem linAut_mem_linSpace (e : (Fin 8 → ZMod 2) ≃ₗ[ZMod 2] (Fin 8 → ZMod 2))
    (v : Fin 8 → ZMod 2) : ∃ w : Fin 8 → ZMod 2, linAut e (linForm v) = linForm w := by
  refine ⟨fun j ↦ ∑ k : Fin 8, v k * e (Pi.single j 1) k, ?_⟩
  rw [linForm_eq_sum_var, map_sum]
  simp_rw [map_smul, linAut_var, linForm_eq_sum_var, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_smul]

/-- Cubic top-degree equivariance of `linAut e` on `linForm v ∧ q` for `q, linAut e q ∈ T4`. -/
theorem linAut_wedge_linForm_T4 (e : (Fin 8 → ZMod 2) ≃ₗ[ZMod 2] (Fin 8 → ZMod 2))
    (v : Fin 8 → ZMod 2) {q : BoolANF (Fin 8)} (hq : q ∈ T4) (heq : linAut e q ∈ T4) :
    ∃ w : Fin 8 → ZMod 2,
      linAut e (linForm v) = linForm w ∧
      linAut e (wedge (linForm v) q) + wedge (linForm w) (linAut e q) ∈ degLe (Fin 8) 2 := by
  obtain ⟨w, hw⟩ := linAut_mem_linSpace e v
  refine ⟨w, hw, ?_⟩
  have hdiff : ∀ (u : Fin 8 → ZMod 2) (a : BoolANF (Fin 8)), a ∈ T4 →
      linForm u * a + wedge (linForm u) a ∈ degLe (Fin 8) 2 := fun u a ha ↦ by
    have hdeg3 : linForm u * a ∈ degLe (Fin 8) 3 :=
      mul_mem_degLe (linForm_mem_affSpace u)
        (homogSpace_le_degLe 2 (mulTargetSpace_le_homogSpace 4 ha))
    have htop : homogPart 3 (linForm u * a) = wedge (linForm u) a := by
      have := homogPart_mul_top (p := 1) (q := 2) (linForm_mem_affSpace u)
        (homogSpace_le_degLe 2 (mulTargetSpace_le_homogSpace 4 ha))
      rwa [homogPart_eq_self_of_mem (linForm_mem_linSpace u),
        homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 ha)] at this
    rw [mem_degLe_iff]; intro S hS
    by_cases h3 : S.card = 3
    · have := congr_arg (fun f : BoolANF (Fin 8) ↦ f.coeff S) htop
      rw [homogPart_coeff, ite_eq_left h3] at this
      rw [add_coeff, this, CharTwo.add_self_eq_zero]
    · rw [add_coeff, (mem_degLe_iff.mp hdeg3) S (by omega),
        (mem_homogSpace_iff.mp (wedge_mem_homogSpace (linForm_mem_linSpace u)
          (mulTargetSpace_le_homogSpace 4 ha))) S h3, add_zero]
  have h1' := linAut_mem_degLe e (hdiff v q hq)
  rw [map_add, map_mul, hw] at h1'
  have hsum := Submodule.add_mem _ h1' (hdiff w (linAut e q) heq)
  have hcancel : (linForm w * linAut e q + linAut e (wedge (linForm v) q)) +
      (linForm w * linAut e q + wedge (linForm w) (linAut e q)) =
      linAut e (wedge (linForm v) q) + wedge (linForm w) (linAut e q) := by
    calc (linForm w * linAut e q + linAut e (wedge (linForm v) q)) +
          (linForm w * linAut e q + wedge (linForm w) (linAut e q))
        = (linForm w * linAut e q + linForm w * linAut e q) +
          (linAut e (wedge (linForm v) q) + wedge (linForm w) (linAut e q)) := by abel
      _ = _ := by rw [add_self, zero_add]
  rwa [hcancel] at hsum

/-- Degree-3 wedge vanishing equivariance for an involutive `linAut e`. -/
theorem linAut_wedge_eq_zero_iff (e : (Fin 8 → ZMod 2) ≃ₗ[ZMod 2] (Fin 8 → ZMod 2))
    (he_inv : ∀ f, linAut e (linAut e f) = f)
    {v w : Fin 8 → ZMod 2} {q : BoolANF (Fin 8)} (hq : q ∈ T4) (heq : linAut e q ∈ T4)
    (hw : linAut e (linForm v) = linForm w) :
    wedge (linForm w) (linAut e q) = 0 ↔ wedge (linForm v) q = 0 := by
  have hfwd : ∀ (a b : Fin 8 → ZMod 2) (r : BoolANF (Fin 8)),
      r ∈ T4 → linAut e r ∈ T4 → linAut e (linForm a) = linForm b →
      wedge (linForm b) (linAut e r) = 0 → wedge (linForm a) r = 0 := by
    intro a b r hr her hab h0
    obtain ⟨b', hb', hdiff⟩ := linAut_wedge_linForm_T4 e a hr her
    have : b' = b := linForm_injective (hb'.symm.trans hab); subst this
    rw [h0, add_zero] at hdiff
    have hdeg := linAut_mem_degLe e hdiff
    rw [he_inv] at hdeg
    ext S
    by_cases h3 : S.card = 3
    · exact (mem_degLe_iff.mp hdeg) S (by omega)
    · exact (mem_homogSpace_iff.mp (wedge_mem_homogSpace (linForm_mem_linSpace a)
        (mulTargetSpace_le_homogSpace 4 hr))) S h3
  refine ⟨hfwd v w q hq heq hw, fun h0 ↦ ?_⟩
  have hw' : linAut e (linForm w) = linForm v := by rw [← hw, he_inv]
  have hr' : linAut e (linAut e q) = q := he_inv q
  exact hfwd w v (linAut e q) heq (hr'.symm ▸ hq) hw' (hr'.symm ▸ h0)

/-- Degree-5 wedge equivariance of `linAut e` on `(linForm v ∧ q) ∧ t` for `q, t ∈ T4`. -/
theorem linAut_wedge5_eq_zero_iff (e : (Fin 8 → ZMod 2) ≃ₗ[ZMod 2] (Fin 8 → ZMod 2))
    (he_inv : ∀ f, linAut e (linAut e f) = f)
    {v w : Fin 8 → ZMod 2} {q t : BoolANF (Fin 8)}
    (hq : q ∈ T4) (heq : linAut e q ∈ T4) (ht : t ∈ T4) (het : linAut e t ∈ T4)
    (hw : linAut e (linForm v) = linForm w) :
    wedge (wedge (linForm w) (linAut e q)) (linAut e t) = 0 ↔
      wedge (wedge (linForm v) q) t = 0 := by
  have hiff : ∀ {u : Fin 8 → ZMod 2} {a b : BoolANF (Fin 8)},
      a ∈ T4 → b ∈ T4 →
      (wedge (wedge (linForm u) a) b = 0 ↔ linForm u * a * b ∈ degLe (Fin 8) 4) := by
    intro u a b ha hb
    have hu1 : linForm u ∈ degLe (Fin 8) 1 := linForm_mem_affSpace u
    have ha2 : a ∈ degLe (Fin 8) 2 := homogSpace_le_degLe 2 (mulTargetSpace_le_homogSpace 4 ha)
    have hb2 : b ∈ degLe (Fin 8) 2 := homogSpace_le_degLe 2 (mulTargetSpace_le_homogSpace 4 hb)
    have hua3 : linForm u * a ∈ degLe (Fin 8) 3 := mul_mem_degLe hu1 ha2
    have hprod5 : linForm u * a * b ∈ degLe (Fin 8) 5 := mul_mem_degLe hua3 hb2
    have htop3 : homogPart 3 (linForm u * a) = wedge (linForm u) a := by
      have := homogPart_mul_top (p := 1) (q := 2) hu1 ha2
      rwa [homogPart_eq_self_of_mem (linForm_mem_linSpace u),
        homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 ha)] at this
    have htop5 : homogPart 5 (linForm u * a * b) = wedge (wedge (linForm u) a) b := by
      have := homogPart_mul_top (p := 3) (q := 2) hua3 hb2
      rwa [htop3, homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 hb)] at this
    constructor
    · intro h0; rw [mem_degLe_iff]; intro S hS
      by_cases h5 : S.card = 5
      · have := congr_arg (fun f : BoolANF (Fin 8) ↦ f.coeff S) (htop5.trans h0)
        simpa [homogPart_coeff, h5] using this
      · exact (mem_degLe_iff.mp hprod5) S (by omega)
    · intro h4; rw [← htop5]; ext S; rw [homogPart_coeff, zero_coeff]
      split_ifs with h5
      · exact (mem_degLe_iff.mp h4) S (by omega)
      · rfl
  rw [hiff heq het, hiff hq ht, ← hw, ← map_mul, ← map_mul]
  exact ⟨fun h ↦ by simpa [he_inv] using linAut_mem_degLe e h, fun h ↦ linAut_mem_degLe e h⟩

/-- **Lemma `lem:anndichotomy`** (*annihilator dichotomy*):
let `h = wedge (linForm M) G ≠ 0` with `G ∈ R4 \ {0}`. If `targetAnn h` contains a target outside
`R4`, then `h` is anchored at a single rational place `r_θ` (`θ ∈ {0, 1, ∞}`), and
`Module.finrank (ZMod 2) (targetAnn h) ∈ {2, 3}`. -/
theorem annihilator_dichotomy {M : Fin 8 → ZMod 2} {G : BoolANF (Fin 8)}
    (hG : G ∈ R4) (hG0 : G ≠ 0) (hh0 : wedge (linForm M) G ≠ 0)
    (hmeet : ∃ t ∈ targetAnn (wedge (linForm M) G), t ∉ R4) :
    (∃ M' : Fin 8 → ZMod 2,
      wedge (linForm M) G = wedge (linForm M') r0 ∨
      wedge (linForm M) G = wedge (linForm M') r1 ∨
      wedge (linForm M) G = wedge (linForm M') rInf) ∧
    (Module.finrank (ZMod 2) (targetAnn (wedge (linForm M) G)) = 2 ∨
      Module.finrank (ZMod 2) (targetAnn (wedge (linForm M) G)) = 3) := by
  have hdim_r0 : ∀ v : Fin 8 → ZMod 2, wedge (linForm v) r0 ≠ 0 →
      Module.finrank (ZMod 2) (targetAnn (wedge (linForm v) r0)) = 2 ∨
      Module.finrank (ZMod 2) (targetAnn (wedge (linForm v) r0)) = 3 := by
    intro v hv
    have hvP0 : v ∉ P0 := fun h ↦ hv (linForm_wedge_r0_eq_zero_of_mem_P0 h)
    have htc := tail_place_classification hvP0
    by_cases hK0 : v ∈ K0
    · exact Or.inr (htc.1 hK0).2
    · by_cases hInf : v ∈ P0 ⊔ PInf
      · exact Or.inr (htc.2.1 hInf).2
      · by_cases h1 : v ∈ P0 ⊔ P1
        · exact Or.inr (htc.2.2.1 h1).2
        · exact Or.inl (htc.2.2.2 hK0 hInf h1).2
  have hdim_via_aut : ∀ (e : (Fin 8 → ZMod 2) ≃ₗ[ZMod 2] (Fin 8 → ZMod 2))
      (he_inv : ∀ f, linAut e (linAut e f) = f)
      (heT : ∀ f ∈ T4, linAut e f ∈ T4)
      (q : BoolANF (Fin 8)) (hq : q ∈ T4) (heq : linAut e q = r0)
      (v : Fin 8 → ZMod 2) (hv : wedge (linForm v) q ≠ 0),
      Module.finrank (ZMod 2) (targetAnn (wedge (linForm v) q)) = 2 ∨
      Module.finrank (ZMod 2) (targetAnn (wedge (linForm v) q)) = 3 := by
    intro e he_inv heT q hq heq v hv
    obtain ⟨w, hw⟩ := linAut_mem_linSpace e v
    have heqT : linAut e q ∈ T4 := heq ▸ R4_le_T4 r0_mem_R4
    have hw0 : wedge (linForm w) r0 ≠ 0 := fun h0 ↦
      hv ((linAut_wedge_eq_zero_iff e he_inv hq heqT hw).mp (heq.symm ▸ h0))
    have hequiv : targetAnn (wedge (linForm v) q) ≃ₗ[ZMod 2] targetAnn (wedge (linForm w) r0) :=
      { toFun := fun t ↦ ⟨linAut e t.1, mem_targetAnn_iff.mpr ⟨heT t.1 (mem_targetAnn_iff.mp t.2).1,
          heq ▸ (linAut_wedge5_eq_zero_iff e he_inv hq heqT (mem_targetAnn_iff.mp t.2).1
            (heT t.1 (mem_targetAnn_iff.mp t.2).1) hw).mpr (mem_targetAnn_iff.mp t.2).2⟩⟩
        invFun := fun t ↦ ⟨linAut e t.1, mem_targetAnn_iff.mpr
          ⟨heT t.1 (mem_targetAnn_iff.mp t.2).1,
          (linAut_wedge5_eq_zero_iff e he_inv hq heqT (heT t.1 (mem_targetAnn_iff.mp t.2).1)
            (by rw [he_inv]; exact (mem_targetAnn_iff.mp t.2).1) hw).mp
            (by rw [heq, he_inv]; exact (mem_targetAnn_iff.mp t.2).2)⟩⟩
        left_inv := fun t ↦ Subtype.ext (he_inv t.1)
        right_inv := fun t ↦ Subtype.ext (he_inv t.1)
        map_add' := fun a b ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun d a ↦ Subtype.ext (map_smul _ _ _) }
    rw [hequiv.finrank_eq]
    exact hdim_r0 w hw0
  -- Weight-3 (`r0 + r1 + rInf`) has no annihilator outside `R4`.
  have hno_wt3 : ∀ v : Fin 8 → ZMod 2, wedge (linForm v) (r0 + r1 + rInf) ≠ 0 →
      ¬ (∃ t ∈ targetAnn (wedge (linForm v) (r0 + r1 + rInf)), t ∉ R4) := by
    intro v hv ⟨t, ht, htnot⟩
    have hdec3 : ∀ (hi : Fin 8) (lo : Fin 16) (y : Fin 16),
        let c := decodeBool7 hi lo; let m := decodeBool4 y
        wedge5All ![false, true, true, true, true, true, false] c m = true →
        ¬ (c 1 = c 2 ∧ c 2 = c 3 ∧ c 3 = c 4 ∧ c 4 = c 5) →
        m 0 = false ∧ m 1 = false ∧ m 2 = false ∧ m 3 = false := by
      decide
    rcases mem_T4_iff.mp (mem_targetAnn_iff.mp ht).1 with ⟨c, rfl⟩
    obtain ⟨cb, hcb⟩ := vec_eq_b2z c
    obtain ⟨vb, hvb⟩ := vec_eq_b2z v
    have hcnotR : ¬ (cb 1 = cb 2 ∧ cb 2 = cb 3 ∧ cb 3 = cb 4 ∧ cb 4 = cb 5) := by
      rintro ⟨h12, h23, h34, h45⟩
      apply htnot
      have hform : targetForm c = (c 0 + c 1) • r0 + c 1 • r1 + (c 6 + c 1) • rInf := by
        rw [r0_eq_targetForm, r1_eq_targetForm, rInf_eq_targetForm, ← targetForm_smul,
          ← targetForm_smul, ← targetForm_smul, ← targetForm_add, ← targetForm_add]
        congr 1; funext s
        have hadd : ∀ x y : ZMod 2, x + y + y = x := by decide
        have hadd' : ∀ x y : ZMod 2, y + (x + y) = x := by decide
        fin_cases s <;>
          simp [r0Vec_apply, r1Vec_apply, rInfVec_apply, hcb, h12, h23, h34, h45, hadd, hadd']
      rw [hform]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ r0_mem_R4)
        (Submodule.smul_mem _ _ r1_mem_R4)) (Submodule.smul_mem _ _ rInf_mem_R4)
    have hgb : r0 + r1 + rInf = targetForm (fun i ↦ b2z ((![false, true, true, true, true, true,
        false] : Fin 7 → Bool) i)) := by
      rw [r0_eq_targetForm, r1_eq_targetForm, rInf_eq_targetForm, ← targetForm_add,
        ← targetForm_add]
      congr 1; funext s; fin_cases s <;> decide
    have hw := (mem_targetAnn_iff.mp ht).2
    rw [hvb, hgb, hcb] at hw
    obtain ⟨ha_all, hb_all⟩ := wedge5All_of_wedge_eq_zero _ cb vb hw
    obtain ⟨hi, lo, hxc⟩ := exists_decodeBool7 cb
    obtain ⟨ya, hya⟩ := exists_decodeBool4 (fun i : Fin 4 ↦ vb ⟨i.1, by omega⟩)
    obtain ⟨yb, hyb⟩ := exists_decodeBool4 (fun j : Fin 4 ↦ vb ⟨4 + j.1, by omega⟩)
    have h0123 := hdec3 hi lo ya (by rw [hxc, hya]; exact ha_all) (by rw [hxc]; exact hcnotR)
    have h4567 := hdec3 hi lo yb (by rw [hxc, hyb]; exact hb_all) (by rw [hxc]; exact hcnotR)
    rw [hya] at h0123; rw [hyb] at h4567
    change vb 0 = false ∧ vb 1 = false ∧ vb 2 = false ∧ vb 3 = false at h0123
    change vb 4 = false ∧ vb 5 = false ∧ vb 6 = false ∧ vb 7 = false at h4567
    obtain ⟨h0, h1, h2, h3⟩ := h0123
    obtain ⟨h4, h5, h6, h7⟩ := h4567
    have hv0 : v = 0 := by
      rw [hvb]; funext k; fin_cases k <;> simp [h0, h1, h2, h3, h4, h5, h6, h7]
    exact hv (by rw [hv0, linForm_zero, map_zero, LinearMap.zero_apply])
  -- Weight-2 (`r0 + rInf`) collapses to `P0` or `PInf`.
  have hwt2_0Inf : ∀ v : Fin 8 → ZMod 2, wedge (linForm v) (r0 + rInf) ≠ 0 →
      (∃ t ∈ targetAnn (wedge (linForm v) (r0 + rInf)), t ∉ R4) →
      v ∈ P0 ∨ v ∈ PInf := by
    intro v hv ⟨t, ht, htnot⟩
    have hdec2 : ∀ (hi : Fin 8) (lo : Fin 16) (y : Fin 16),
        let c := decodeBool7 hi lo; let m := decodeBool4 y
        wedge5All ![true, false, false, false, false, false, true] c m = true →
        ¬ (c 1 = c 2 ∧ c 2 = c 3 ∧ c 3 = c 4 ∧ c 4 = c 5) →
        (c 1 = true ∧ c 2 = false ∧ c 3 = false ∧ c 4 = false ∧ c 5 = false ∧
          m 0 = false ∧ m 1 = false ∧ m 2 = false) ∨
        (c 1 = false ∧ c 2 = false ∧ c 3 = false ∧ c 4 = false ∧ c 5 = true ∧
          m 1 = false ∧ m 2 = false ∧ m 3 = false) ∨
        (m 0 = false ∧ m 1 = false ∧ m 2 = false ∧ m 3 = false) := by
      decide
    rcases mem_T4_iff.mp (mem_targetAnn_iff.mp ht).1 with ⟨c, rfl⟩
    obtain ⟨cb, hcb⟩ := vec_eq_b2z c
    obtain ⟨vb, hvb⟩ := vec_eq_b2z v
    have hcnotR : ¬ (cb 1 = cb 2 ∧ cb 2 = cb 3 ∧ cb 3 = cb 4 ∧ cb 4 = cb 5) := by
      rintro ⟨h12, h23, h34, h45⟩
      apply htnot
      have hform : targetForm c = (c 0 + c 1) • r0 + c 1 • r1 + (c 6 + c 1) • rInf := by
        rw [r0_eq_targetForm, r1_eq_targetForm, rInf_eq_targetForm, ← targetForm_smul,
          ← targetForm_smul, ← targetForm_smul, ← targetForm_add, ← targetForm_add]
        congr 1; funext s
        have hadd : ∀ x y : ZMod 2, x + y + y = x := by decide
        have hadd' : ∀ x y : ZMod 2, y + (x + y) = x := by decide
        fin_cases s <;>
          simp [r0Vec_apply, r1Vec_apply, rInfVec_apply, hcb, h12, h23, h34, h45, hadd, hadd']
      rw [hform]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ r0_mem_R4)
        (Submodule.smul_mem _ _ r1_mem_R4)) (Submodule.smul_mem _ _ rInf_mem_R4)
    have hgb : r0 + rInf = targetForm (fun i ↦ b2z ((![true, false, false, false, false, false,
        true] : Fin 7 → Bool) i)) := by
      rw [r0_eq_targetForm, rInf_eq_targetForm, ← targetForm_add]
      congr 1; funext s; fin_cases s <;> decide
    have hw := (mem_targetAnn_iff.mp ht).2
    rw [hvb, hgb, hcb] at hw
    obtain ⟨ha_all, hb_all⟩ := wedge5All_of_wedge_eq_zero _ cb vb hw
    obtain ⟨hi, lo, hxc⟩ := exists_decodeBool7 cb
    obtain ⟨ya, hya⟩ := exists_decodeBool4 (fun i : Fin 4 ↦ vb ⟨i.1, by omega⟩)
    obtain ⟨yb, hyb⟩ := exists_decodeBool4 (fun j : Fin 4 ↦ vb ⟨4 + j.1, by omega⟩)
    have hca := hdec2 hi lo ya (by rw [hxc, hya]; exact ha_all) (by rw [hxc]; exact hcnotR)
    have hcb' := hdec2 hi lo yb (by rw [hxc, hyb]; exact hb_all) (by rw [hxc]; exact hcnotR)
    rw [hxc, hya] at hca; rw [hxc, hyb] at hcb'
    change (cb 1 = true ∧ cb 2 = false ∧ cb 3 = false ∧ cb 4 = false ∧ cb 5 = false ∧
        vb 0 = false ∧ vb 1 = false ∧ vb 2 = false) ∨
      (cb 1 = false ∧ cb 2 = false ∧ cb 3 = false ∧ cb 4 = false ∧ cb 5 = true ∧
        vb 1 = false ∧ vb 2 = false ∧ vb 3 = false) ∨
      (vb 0 = false ∧ vb 1 = false ∧ vb 2 = false ∧ vb 3 = false) at hca
    change (cb 1 = true ∧ cb 2 = false ∧ cb 3 = false ∧ cb 4 = false ∧ cb 5 = false ∧
        vb 4 = false ∧ vb 5 = false ∧ vb 6 = false) ∨
      (cb 1 = false ∧ cb 2 = false ∧ cb 3 = false ∧ cb 4 = false ∧ cb 5 = true ∧
        vb 5 = false ∧ vb 6 = false ∧ vb 7 = false) ∨
      (vb 4 = false ∧ vb 5 = false ∧ vb 6 = false ∧ vb 7 = false) at hcb'
    have hP0_of : vb 1 = false → vb 2 = false → vb 3 = false →
        vb 5 = false → vb 6 = false → vb 7 = false → v ∈ P0 := by
      intro h1 h2 h3 h5 h6 h7
      rw [P0_eq_span, Submodule.mem_span_pair]
      exact ⟨v 0, v 4, by
        rw [hvb]; funext k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, aVec_apply, bVec_apply]
        fin_cases k <;> simp [h1, h2, h3, h5, h6, h7]⟩
    have hPInf_of : vb 0 = false → vb 1 = false → vb 2 = false →
        vb 4 = false → vb 5 = false → vb 6 = false → v ∈ PInf := by
      intro h0 h1 h2 h4 h5 h6
      rw [PInf_eq_span, Submodule.mem_span_pair]
      exact ⟨v 3, v 7, by
        rw [hvb]; funext k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, aVec_apply, bVec_apply]
        fin_cases k <;> simp [h0, h1, h2, h4, h5, h6]⟩
    rcases hca with ⟨hc1, _, _, _, hc5, hm0, hm1, hm2⟩ | ⟨hc1, _, _, _, hc5, hm1, hm2, hm3⟩ |
        ⟨hm0, hm1, hm2, hm3⟩
    · rcases hcb' with ⟨_, _, _, _, _, hn4, hn5, hn6⟩ | ⟨hc1', _, _, _, _, _, _, _⟩ |
          ⟨hn4, hn5, hn6, _⟩
      · exact Or.inr (hPInf_of hm0 hm1 hm2 hn4 hn5 hn6)
      · exact absurd (hc1.symm.trans hc1') (by decide)
      · exact Or.inr (hPInf_of hm0 hm1 hm2 hn4 hn5 hn6)
    · rcases hcb' with ⟨hc1', _, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, hn5, hn6, hn7⟩ |
          ⟨_, hn5, hn6, hn7⟩
      · exact absurd (hc1.symm.trans hc1') (by decide)
      · exact Or.inl (hP0_of hm1 hm2 hm3 hn5 hn6 hn7)
      · exact Or.inl (hP0_of hm1 hm2 hm3 hn5 hn6 hn7)
    · rcases hcb' with ⟨_, _, _, _, _, hn4, hn5, hn6⟩ | ⟨_, _, _, _, _, hn5, hn6, hn7⟩ |
          ⟨hn4, hn5, hn6, hn7⟩
      · exact Or.inr (hPInf_of hm0 hm1 hm2 hn4 hn5 hn6)
      · exact Or.inl (hP0_of hm1 hm2 hm3 hn5 hn6 hn7)
      · exact Or.inl (hP0_of hm1 hm2 hm3 hn5 hn6 hn7)
  -- Weight-2 (`r1 + rInf`) reduces to `hwt2_0Inf` via `swap01Aut`.
  have h01_inv : ∀ f, linAut swap01Lin (linAut swap01Lin f) = f :=
    fun f ↦ by simpa only [← swap01Aut_eq_linAut] using swap01Aut_invol f
  have h0I_inv : ∀ f, linAut swap0InfLin (linAut swap0InfLin f) = f :=
    fun f ↦ by simpa only [← swap0InfAut_eq_linAut] using swap0InfAut_invol f
  have h01_T : ∀ f ∈ T4, linAut swap01Lin f ∈ T4 :=
    fun f hf ↦ by simpa only [← swap01Aut_eq_linAut] using swap01Aut_mem_T4 hf
  have h0I_T : ∀ f ∈ T4, linAut swap0InfLin f ∈ T4 :=
    fun f hf ↦ by simpa only [← swap0InfAut_eq_linAut] using swap0InfAut_mem_T4 hf
  have h01_r1 : linAut swap01Lin r1 = r0 := by rw [← swap01Aut_eq_linAut]; exact swap01Aut_r1
  have h01_rInf : linAut swap01Lin rInf = rInf := by
    rw [← swap01Aut_eq_linAut]; exact swap01Aut_rInf
  have h0I_r0 : linAut swap0InfLin r0 = rInf := by
    rw [← swap0InfAut_eq_linAut]; exact swap0InfAut_r0
  have h0I_r1 : linAut swap0InfLin r1 = r1 := by rw [← swap0InfAut_eq_linAut]; exact swap0InfAut_r1
  have h0I_rInf : linAut swap0InfLin rInf = r0 := by
    rw [← swap0InfAut_eq_linAut]; exact swap0InfAut_rInf
  have hwt2_1Inf : ∀ v : Fin 8 → ZMod 2, wedge (linForm v) (r1 + rInf) ≠ 0 →
      (∃ t ∈ targetAnn (wedge (linForm v) (r1 + rInf)), t ∉ R4) →
      v ∈ P1 ∨ v ∈ PInf := by
    intro v hv ⟨t, ht, htnot⟩
    obtain ⟨w, hw⟩ := linAut_mem_linSpace swap01Lin v
    have hq_T : r1 + rInf ∈ T4 := R4_le_T4 (Submodule.add_mem _ r1_mem_R4 rInf_mem_R4)
    have hq_img : linAut swap01Lin (r1 + rInf) = r0 + rInf := by
      rw [map_add, h01_r1, h01_rInf]
    have hq_imgT : linAut swap01Lin (r1 + rInf) ∈ T4 := h01_T _ hq_T
    have hw_ne0 : wedge (linForm w) (r0 + rInf) ≠ 0 := fun h0 ↦
      hv ((linAut_wedge_eq_zero_iff swap01Lin h01_inv hq_T hq_imgT hw).mp (hq_img.symm ▸ h0))
    have hmeet' : ∃ t' ∈ targetAnn (wedge (linForm w) (r0 + rInf)), t' ∉ R4 := by
      refine ⟨linAut swap01Lin t, mem_targetAnn_iff.mpr ⟨h01_T _ (mem_targetAnn_iff.mp ht).1, ?_⟩,
        fun h ↦ htnot (by
          rw [← swap01Aut_eq_linAut] at h
          simpa [swap01Aut_invol] using swap01Aut_mem_R4 h)⟩
      rw [← hq_img]
      exact (linAut_wedge5_eq_zero_iff swap01Lin h01_inv hq_T hq_imgT
        (mem_targetAnn_iff.mp ht).1 (h01_T _ (mem_targetAnn_iff.mp ht).1) hw).mpr
        (mem_targetAnn_iff.mp ht).2
    rcases hwt2_0Inf w hw_ne0 hmeet' with hwP0 | hwPInf
    · left
      have hM1 : wedge (linForm v) r1 = 0 :=
        (linAut_wedge_eq_zero_iff swap01Lin h01_inv (R4_le_T4 r1_mem_R4)
          (h01_r1 ▸ R4_le_T4 r0_mem_R4) hw).mp
          (h01_r1.symm ▸ linForm_wedge_r0_eq_zero_of_mem_P0 hwP0)
      exact (cubic_rationalPlace_direct_sum (v₀ := 0) (v₁ := v) (vInf := 0)
        (by simpa using hM1)).2.1
    · right
      have hMI : wedge (linForm v) rInf = 0 :=
        (linAut_wedge_eq_zero_iff swap01Lin h01_inv (R4_le_T4 rInf_mem_R4)
          (by rw [h01_rInf]; exact R4_le_T4 rInf_mem_R4) hw).mp
          (by rw [h01_rInf]; exact linForm_wedge_rInf_eq_zero_of_mem_PInf hwPInf)
      exact (cubic_rationalPlace_direct_sum (v₀ := 0) (v₁ := 0) (vInf := v)
        (by simpa using hMI)).2.2
  -- Weight-2 (`r0 + r1`) reduces to `hwt2_1Inf` via `swap0InfAut`.
  have hwt2_01 : ∀ v : Fin 8 → ZMod 2, wedge (linForm v) (r0 + r1) ≠ 0 →
      (∃ t ∈ targetAnn (wedge (linForm v) (r0 + r1)), t ∉ R4) →
      v ∈ P0 ∨ v ∈ P1 := by
    intro v hv ⟨t, ht, htnot⟩
    obtain ⟨w, hw⟩ := linAut_mem_linSpace swap0InfLin v
    have hq_T : r0 + r1 ∈ T4 := R4_le_T4 (Submodule.add_mem _ r0_mem_R4 r1_mem_R4)
    have hq_img : linAut swap0InfLin (r0 + r1) = r1 + rInf := by
      rw [map_add, h0I_r0, h0I_r1, add_comm]
    have hq_imgT : linAut swap0InfLin (r0 + r1) ∈ T4 := h0I_T _ hq_T
    have hw_ne0 : wedge (linForm w) (r1 + rInf) ≠ 0 := fun h0 ↦
      hv ((linAut_wedge_eq_zero_iff swap0InfLin h0I_inv hq_T hq_imgT hw).mp
        (hq_img.symm ▸ h0))
    have hmeet' : ∃ t' ∈ targetAnn (wedge (linForm w) (r1 + rInf)), t' ∉ R4 := by
      refine ⟨linAut swap0InfLin t,
        mem_targetAnn_iff.mpr ⟨h0I_T _ (mem_targetAnn_iff.mp ht).1, ?_⟩,
        fun h ↦ htnot (by
          rw [← swap0InfAut_eq_linAut] at h
          simpa [swap0InfAut_invol] using swap0InfAut_mem_R4 h)⟩
      rw [← hq_img]
      exact (linAut_wedge5_eq_zero_iff swap0InfLin h0I_inv hq_T hq_imgT
        (mem_targetAnn_iff.mp ht).1 (h0I_T _ (mem_targetAnn_iff.mp ht).1) hw).mpr
        (mem_targetAnn_iff.mp ht).2
    rcases hwt2_1Inf w hw_ne0 hmeet' with hwP1 | hwPInf
    · right
      have hM1 : wedge (linForm v) r1 = 0 :=
        (linAut_wedge_eq_zero_iff swap0InfLin h0I_inv (R4_le_T4 r1_mem_R4)
          (by rw [h0I_r1]; exact R4_le_T4 r1_mem_R4) hw).mp
          (by rw [h0I_r1]; exact linForm_wedge_r1_eq_zero_of_mem_P1 hwP1)
      exact (cubic_rationalPlace_direct_sum (v₀ := 0) (v₁ := v) (vInf := 0)
        (by simpa using hM1)).2.1
    · left
      have hM0 : wedge (linForm v) r0 = 0 :=
        (linAut_wedge_eq_zero_iff swap0InfLin h0I_inv (R4_le_T4 r0_mem_R4)
          (h0I_r0 ▸ R4_le_T4 rInf_mem_R4) hw).mp
          (h0I_r0.symm ▸ linForm_wedge_rInf_eq_zero_of_mem_PInf hwPInf)
      exact (cubic_rationalPlace_direct_sum (v₀ := v) (v₁ := 0) (vInf := 0)
        (by simpa using hM0)).1
  -- Case split on the 7 nonzero elements of `R4`.
  rcases mem_R4_iff.mp hG with ⟨a0, a1, ai, rfl⟩
  rcases zmod2_eq_zero_or_one a0 with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one a1 with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one ai with rfl | rfl
  · exact absurd (by simp) hG0
  · have hGeq : (0 : ZMod 2) • r0 + (0 : ZMod 2) • r1 + (1 : ZMod 2) • rInf = rInf := by simp
    rw [hGeq] at hh0 ⊢
    exact ⟨⟨M, Or.inr (Or.inr rfl)⟩,
      hdim_via_aut swap0InfLin h0I_inv h0I_T rInf (R4_le_T4 rInf_mem_R4) h0I_rInf M hh0⟩
  · have hGeq : (0 : ZMod 2) • r0 + (1 : ZMod 2) • r1 + (0 : ZMod 2) • rInf = r1 := by simp
    rw [hGeq] at hh0 ⊢
    exact ⟨⟨M, Or.inr (Or.inl rfl)⟩,
      hdim_via_aut swap01Lin h01_inv h01_T r1 (R4_le_T4 r1_mem_R4) h01_r1 M hh0⟩
  · have hGeq : (0 : ZMod 2) • r0 + (1 : ZMod 2) • r1 + (1 : ZMod 2) • rInf = r1 + rInf := by simp
    rw [hGeq] at hh0 hmeet ⊢
    rcases hwt2_1Inf M hh0 hmeet with hM1 | hMI
    · have hcoll : wedge (linForm M) (r1 + rInf) = wedge (linForm M) rInf := by
        rw [map_add, linForm_wedge_r1_eq_zero_of_mem_P1 hM1, zero_add]
      rw [hcoll] at hh0 ⊢
      exact ⟨⟨M, Or.inr (Or.inr rfl)⟩,
        hdim_via_aut swap0InfLin h0I_inv h0I_T rInf (R4_le_T4 rInf_mem_R4) h0I_rInf M hh0⟩
    · have hcoll : wedge (linForm M) (r1 + rInf) = wedge (linForm M) r1 := by
        rw [map_add, linForm_wedge_rInf_eq_zero_of_mem_PInf hMI, add_zero]
      rw [hcoll] at hh0 ⊢
      exact ⟨⟨M, Or.inr (Or.inl rfl)⟩,
        hdim_via_aut swap01Lin h01_inv h01_T r1 (R4_le_T4 r1_mem_R4) h01_r1 M hh0⟩
  · have hGeq : (1 : ZMod 2) • r0 + (0 : ZMod 2) • r1 + (0 : ZMod 2) • rInf = r0 := by simp
    rw [hGeq] at hh0 ⊢
    exact ⟨⟨M, Or.inl rfl⟩, hdim_r0 M hh0⟩
  · have hGeq : (1 : ZMod 2) • r0 + (0 : ZMod 2) • r1 + (1 : ZMod 2) • rInf = r0 + rInf := by simp
    rw [hGeq] at hh0 hmeet ⊢
    rcases hwt2_0Inf M hh0 hmeet with hM0 | hMI
    · have hcoll : wedge (linForm M) (r0 + rInf) = wedge (linForm M) rInf := by
        rw [map_add, linForm_wedge_r0_eq_zero_of_mem_P0 hM0, zero_add]
      rw [hcoll] at hh0 ⊢
      exact ⟨⟨M, Or.inr (Or.inr rfl)⟩,
        hdim_via_aut swap0InfLin h0I_inv h0I_T rInf (R4_le_T4 rInf_mem_R4) h0I_rInf M hh0⟩
    · have hcoll : wedge (linForm M) (r0 + rInf) = wedge (linForm M) r0 := by
        rw [map_add, linForm_wedge_rInf_eq_zero_of_mem_PInf hMI, add_zero]
      rw [hcoll] at hh0 ⊢
      exact ⟨⟨M, Or.inl rfl⟩, hdim_r0 M hh0⟩
  · have hGeq : (1 : ZMod 2) • r0 + (1 : ZMod 2) • r1 + (0 : ZMod 2) • rInf = r0 + r1 := by simp
    rw [hGeq] at hh0 hmeet ⊢
    rcases hwt2_01 M hh0 hmeet with hM0 | hM1
    · have hcoll : wedge (linForm M) (r0 + r1) = wedge (linForm M) r1 := by
        rw [map_add, linForm_wedge_r0_eq_zero_of_mem_P0 hM0, zero_add]
      rw [hcoll] at hh0 ⊢
      exact ⟨⟨M, Or.inr (Or.inl rfl)⟩,
        hdim_via_aut swap01Lin h01_inv h01_T r1 (R4_le_T4 r1_mem_R4) h01_r1 M hh0⟩
    · have hcoll : wedge (linForm M) (r0 + r1) = wedge (linForm M) r0 := by
        rw [map_add, linForm_wedge_r1_eq_zero_of_mem_P1 hM1, add_zero]
      rw [hcoll] at hh0 ⊢
      exact ⟨⟨M, Or.inl rfl⟩, hdim_r0 M hh0⟩
  · have hGeq : (1 : ZMod 2) • r0 + (1 : ZMod 2) • r1 + (1 : ZMod 2) • rInf = r0 + r1 + rInf := by
      simp
    rw [hGeq] at hh0 hmeet
    exact absurd hmeet (hno_wt3 M hh0)

end AnnihilatorDichotomy

/-! ## Anchored seed representative (`eq:seedrep`) and Proposition `prop:nogfirst` -/

section NoSeedUsingFirstFeedback

private theorem zmod2_eq_of_add_eq_zero' {a b : ZMod 2} (h : a + b = 0) : a = b := by
  revert a b h; decide

private theorem zmod2_eq_of_add_eq_zero_anf {n : ℕ} {a b : BoolANF (Fin n)} (h : a + b = 0) :
    a = b := by
  calc a = a + (b + b) := by rw [add_self, add_zero]
    _ = (a + b) + b := by abel
    _ = b := by rw [h, zero_add]

/-- **Anchored seed representative (`eq:seedrep`)**:
if a low product `u * v` (`u, v ∈ Aff + R4`) has `homogPart 4 (u * v) = 0` and
`highPart 3 (u * v) = wedge (linForm M) r_0 ≠ 0`, then there exist `M', z : Fin 8 → ZMod 2`
and `b ∈ Aff + R4` such that `M' + M ∈ P_0` (hence `M' ∉ P_0`, `wedge (linForm M') r_0 =
wedge (linForm M) r_0`) and `u * v = linForm M' * (linForm z + r_0) + b`. -/
theorem exists_anchored_seed_rep {u v : BoolANF (Fin 8)}
    (hu : u ∈ affSpace (Fin 8) ⊔ R4) (hv : v ∈ affSpace (Fin 8) ⊔ R4)
    (h4 : homogPart 4 (u * v) = 0) {M : Fin 8 → ZMod 2}
    (h3 : highPart 3 (u * v) = wedge (linForm M) r0) (hh0 : wedge (linForm M) r0 ≠ 0) :
    ∃ (M' z : Fin 8 → ZMod 2) (b : BoolANF (Fin 8)),
      b ∈ affSpace (Fin 8) ⊔ R4 ∧ M' + M ∈ P0 ∧
      u * v = linForm M' * (linForm z + r0) + b := by
  have huv_deg3 : u * v ∈ degLe (Fin 8) 3 := by
    have hdeg4 := mul_mem_degLe (mem_degLe_two_of_mem_aff_R4 hu) (mem_degLe_two_of_mem_aff_R4 hv)
    rw [mem_degLe_iff]; intro S hS
    by_cases h4s : S.card = 4
    · have := congr_arg (fun f : BoolANF (Fin 8) ↦ f.coeff S) h4
      simpa [homogPart_coeff, h4s] using this
    · exact (mem_degLe_iff.mp hdeg4) S (by omega)
  have h3ne : homogPart 3 (u * v) ≠ 0 := by
    rw [← highPart_three_eq_homogPart_three huv_deg3, h3]; exact hh0
  obtain ⟨G, hG, hG0, N, z, hdiff, hhigh, _⟩ := low_product_normal_form hu hv h4 h3ne
  rcases mem_R4_iff.mp hG with ⟨a0, a1, ai, rfl⟩
  have hsum0 : wedge (linForm (a0 • N + M)) r0 + wedge (linForm (a1 • N)) r1 +
      wedge (linForm (ai • N)) rInf = 0 := by
    have hEq : wedge (linForm N) (a0 • r0 + a1 • r1 + ai • rInf) = wedge (linForm M) r0 :=
      hhigh.symm.trans h3
    have h1 : wedge (linForm N) (a0 • r0 + a1 • r1 + ai • rInf) + wedge (linForm M) r0 = 0 := by
      rw [hEq, add_self]
    simp only [map_add, map_smul, linForm_add, linForm_smul, LinearMap.add_apply,
      LinearMap.smul_apply] at h1 ⊢
    rw [← h1]; abel
  obtain ⟨hP0, hP1, hPInf⟩ := cubic_rationalPlace_direct_sum hsum0
  have ha0 : a0 = 1 := by
    rcases zmod2_eq_zero_or_one a0 with h0 | h1
    · exfalso; rw [h0, zero_smul, zero_add] at hP0
      exact hh0 (linForm_wedge_r0_eq_zero_of_mem_P0 hP0)
    · exact h1
  subst ha0; rw [one_smul] at hP0
  have hterm1 : linForm N * (a1 • r1) ∈ R4 := by
    rw [mul_smul_comm, ← smul_mul_assoc, ← linForm_smul]
    exact linForm_mul_r1_of_mem_P1 hP1
  have htermInf : linForm N * (ai • rInf) ∈ R4 := by
    rw [mul_smul_comm, ← smul_mul_assoc, ← linForm_smul]
    exact linForm_mul_rInf_of_mem_PInf hPInf
  have hdiff' : u * v + linForm N * (linForm z + r0) ∈ affSpace (Fin 8) ⊔ R4 := by
    have heq : u * v + linForm N * (linForm z + r0) =
        (u * v + linForm N * (linForm z + ((1 : ZMod 2) • r0 + a1 • r1 + ai • rInf))) +
          (linForm N * (a1 • r1) + linForm N * (ai • rInf)) := by
      simp only [one_smul, mul_add]
      have hchar : (2 : BoolANF (Fin 8)) = 0 := by rw [← one_add_one_eq_two]; exact add_self 1
      ring_nf; simp [hchar]
    rw [heq]
    exact Submodule.add_mem _ hdiff (Submodule.mem_sup_right (Submodule.add_mem _ hterm1 htermInf))
  refine ⟨N, z, u * v + linForm N * (linForm z + r0), hdiff', hP0, ?_⟩
  calc u * v = (linForm N * (linForm z + r0) + linForm N * (linForm z + r0)) + u * v := by
        rw [add_self, zero_add]
    _ = linForm N * (linForm z + r0) + (u * v + linForm N * (linForm z + r0)) := by abel

/-- On all four rows of `tail_place_classification`, if `F₂ ∈ targetAnn (M ∧ r_0) \ R4` satisfies
`wedge F₂ C = 0` for `C ∈ R4`, then either `C = 0` or (`C = r_0` and `F₂ = E_1 + ε • E_0`). -/
private theorem wedge_tailAnn_R4_eq_zero {M : Fin 8 → ZMod 2} (hM : M ∉ P0)
    {F₂ C : BoolANF (Fin 8)} (hF₂ : F₂ ∈ targetAnn (wedge (linForm M) r0)) (hF₂_not : F₂ ∉ R4)
    (hC : C ∈ R4) (hw : wedge F₂ C = 0) :
    C = 0 ∨ (C = r0 ∧ ∃ ε : ZMod 2, F₂ = E4 1 + ε • E4 0) := by
  have hdec : ∀ (xf yc : Fin 16),
      let vf := decodeBool4 xf; let vc := decodeBool4 yc
      let f0 := vf 0; let f1 := vf 1; let f2 := vf 2; let f6 := vf 3
      let fr := vc 0; let c0 := vc 1; let c1 := vc 2; let ci := vc 3
      ((f2 = true ∧ f6 = false ∧ fr = false) ∨
       (f2 = false ∧ f6 = true ∧ fr = false) ∨
       (f2 = false ∧ f6 = false ∧ fr = true) ∨
       (f2 = false ∧ f6 = false ∧ fr = false)) →
      (f2 = true ∨ f1 = true) →
      (∀ i j k l : Fin 4, i ≠ j → k ≠ l →
        wedge4Bool ![xor f0 fr, xor f1 fr, xor f2 fr, fr, fr, fr, xor f6 fr]
          ![xor c0 c1, c1, c1, c1, c1, c1, xor ci c1] i j k l = false) →
      (c0 = false ∧ c1 = false ∧ ci = false) ∨
      (c0 = true ∧ c1 = false ∧ ci = false ∧ f2 = false ∧ f6 = false ∧ fr = false ∧ f1 = true) := by
    decide
  -- Extract coordinates `(f0, f1, f2, f6, fr)` of `F₂` from `tail_place_classification`.
  have htc := tail_place_classification hM
  have hF₂_coords : ∃ (f0 f1 f2 f6 fr : ZMod 2),
      ((f2 = 1 ∧ f6 = 0 ∧ fr = 0) ∨ (f2 = 0 ∧ f6 = 1 ∧ fr = 0) ∨
       (f2 = 0 ∧ f6 = 0 ∧ fr = 1) ∨ (f2 = 0 ∧ f6 = 0 ∧ fr = 0)) ∧
      F₂ = f0 • E4 0 + f1 • E4 1 + f2 • E4 2 + f6 • E4 6 + fr • r1 := by
    have hE26_rel : E4 2 + E4 3 + E4 4 + E4 5 + E4 6 = r1 + E4 0 + E4 1 := by
      have h1 : E4 0 = targetForm ![1, 0, 0, 0, 0, 0, 0] := r0_eq_E4_zero ▸ r0_eq_targetForm
      have h2 : E4 1 = targetForm ![0, 1, 0, 0, 0, 0, 0] := by
        rw [targetForm_eq_sum, Fin.sum_univ_seven]; simp
      have h3 : E4 2 + E4 3 + E4 4 + E4 5 + E4 6 = targetForm ![0, 0, 1, 1, 1, 1, 1] := by
        rw [targetForm_eq_sum, Fin.sum_univ_seven]; simp [add_assoc]
      rw [h3, r1_eq_targetForm, h1, h2, ← targetForm_add, ← targetForm_add]
      congr 1; funext s; fin_cases s <;> decide
    have hspan3 : ∀ {x y z w : BoolANF (Fin 8)},
        w ∈ Submodule.span (ZMod 2) {x, y, z} → ∃ a b c : ZMod 2, w = a • x + b • y + c • z := by
      intro x y z w hw'
      rw [Submodule.mem_span_insert] at hw'
      rcases hw' with ⟨a, u, hu, rfl⟩
      rcases Submodule.mem_span_pair.mp hu with ⟨b, c, rfl⟩
      exact ⟨a, b, c, by abel⟩
    by_cases hK0 : M ∈ K0
    · rw [(htc.1 hK0).1] at hF₂
      obtain ⟨a, b, c, rfl⟩ := hspan3 hF₂
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · exact ⟨a, b, 0, 0, 0, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)), by simp⟩
      · exact ⟨a, b, 1, 0, 0, Or.inl ⟨rfl, rfl, rfl⟩, by simp⟩
    · by_cases hInf : M ∈ P0 ⊔ PInf
      · rw [(htc.2.1 hInf).1] at hF₂
        obtain ⟨a, b, c, rfl⟩ := hspan3 hF₂
        rcases zmod2_eq_zero_or_one c with rfl | rfl
        · exact ⟨a, b, 0, 0, 0, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)), by simp⟩
        · exact ⟨a, b, 0, 1, 0, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), by simp⟩
      · by_cases h1 : M ∈ P0 ⊔ P1
        · rw [(htc.2.2.1 h1).1] at hF₂
          obtain ⟨a, b, c, rfl⟩ := hspan3 hF₂
          rw [hE26_rel]
          rcases zmod2_eq_zero_or_one c with rfl | rfl
          · exact ⟨a, b, 0, 0, 0, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)), by simp⟩
          · refine ⟨a + 1, b + 1, 0, 0, 1, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)), ?_⟩
            simp only [add_smul, one_smul, zero_smul, add_zero]; abel
        · rw [(htc.2.2.2 hK0 hInf h1).1, Submodule.mem_span_pair] at hF₂
          obtain ⟨a, b, rfl⟩ := hF₂
          exact ⟨a, b, 0, 0, 0, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)), by simp⟩
  obtain ⟨f0, f1, f2, f6, fr, hshape, hF₂_eq⟩ := hF₂_coords
  rcases mem_R4_iff.mp hC with ⟨c0, c1, ci, hC_eq⟩
  obtain ⟨f0b, hf0b⟩ := exists_b2z f0; obtain ⟨f1b, hf1b⟩ := exists_b2z f1
  obtain ⟨f2b, hf2b⟩ := exists_b2z f2; obtain ⟨f6b, hf6b⟩ := exists_b2z f6
  obtain ⟨frb, hfrb⟩ := exists_b2z fr
  obtain ⟨c0b, hc0b⟩ := exists_b2z c0; obtain ⟨c1b, hc1b⟩ := exists_b2z c1
  obtain ⟨cib, hcib⟩ := exists_b2z ci
  subst hf0b hf1b hf2b hf6b hfrb hc0b hc1b hcib
  have hnot_both0 : f2b = true ∨ f1b = true := by
    by_contra h
    have hf2f : f2b = false := by
      cases f2b with | false => rfl | true => exact absurd (Or.inl rfl) h
    have hf1f : f1b = false := by
      cases f1b with | false => rfl | true => exact absurd (Or.inr rfl) h
    apply hF₂_not
    rw [hF₂_eq, hf2f, hf1f]
    simp only [b2z_false, zero_smul, add_zero, ← r0_eq_E4_zero, ← rInf_eq_E4_six]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ r0_mem_R4)
      (Submodule.smul_mem _ _ rInf_mem_R4)) (Submodule.smul_mem _ _ r1_mem_R4)
  have hshape_b : (f2b = true ∧ f6b = false ∧ frb = false) ∨
      (f2b = false ∧ f6b = true ∧ frb = false) ∨ (f2b = false ∧ f6b = false ∧ frb = true) ∨
      (f2b = false ∧ f6b = false ∧ frb = false) := by
    cases f2b <;> cases f6b <;> cases frb <;> simp at hshape ⊢
  have hF₂_tf : F₂ = targetForm (fun i ↦ b2z ((![xor f0b frb, xor f1b frb, xor f2b frb,
      frb, frb, frb, xor f6b frb] : Fin 7 → Bool) i)) := by
    rw [hF₂_eq, ← r0_eq_E4_zero, ← rInf_eq_E4_six, r0_eq_targetForm, rInf_eq_targetForm,
      r1_eq_targetForm]
    have hE1 : E4 1 = targetForm ![0, 1, 0, 0, 0, 0, 0] := by
      rw [targetForm_eq_sum, Fin.sum_univ_seven]; simp
    have hE2 : E4 2 = targetForm ![0, 0, 1, 0, 0, 0, 0] := by
      rw [targetForm_eq_sum, Fin.sum_univ_seven]; simp
    rw [hE1, hE2]
    simp only [← targetForm_smul, ← targetForm_add]
    congr 1; funext s; fin_cases s <;> cases f0b <;> cases f1b <;> cases f2b <;>
      cases f6b <;> cases frb <;> decide
  have hC_tf : C = targetForm (fun i ↦ b2z ((![xor c0b c1b, c1b, c1b, c1b, c1b, c1b,
      xor cib c1b] : Fin 7 → Bool) i)) := by
    rw [hC_eq, r0_eq_targetForm, r1_eq_targetForm, rInf_eq_targetForm]
    simp only [← targetForm_smul, ← targetForm_add]
    congr 1; funext s; fin_cases s <;> cases c0b <;> cases c1b <;> cases cib <;> decide
  have hw4 : ∀ i j k l : Fin 4, i ≠ j → k ≠ l →
      wedge4Bool ![xor f0b frb, xor f1b frb, xor f2b frb, frb, frb, frb, xor f6b frb]
        ![xor c0b c1b, c1b, c1b, c1b, c1b, c1b, xor cib c1b] i j k l = false :=
    fun _ _ _ _ hij hkl ↦
      wedge4Bool_eq_false_of_wedge_eq_zero (by rwa [← hF₂_tf, ← hC_tf]) hij hkl
  obtain ⟨xf, hxf⟩ := exists_decodeBool4 ![f0b, f1b, f2b, f6b]
  obtain ⟨yc, hyc⟩ := exists_decodeBool4 ![frb, c0b, c1b, cib]
  have hres := hdec xf yc
  rw [hxf, hyc] at hres
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hres
  rcases hres hshape_b hnot_both0 hw4 with
      ⟨hc0, hc1, hci⟩ | ⟨hc0, hc1, hci, hf2, hf6, hfr, hf1⟩
  · left; rw [hC_eq, hc0, hc1, hci]; simp
  · right
    refine ⟨by rw [hC_eq, hc0, hc1, hci]; simp, b2z f0b, ?_⟩
    rw [hF₂_eq, hf1, hf2, hf6, hfr]; simp [add_comm]

/-- Canonical `r_0`-anchored case of **Proposition `prop:nogfirst`**:
contradiction from `U = u * v + a`, `F = U * c ∈ Aff + T4`, `quadPart F ∉ R4`,
with `highPart 3 (u * v) = wedge (linForm M) r_0 ≠ 0`. -/
private theorem no_seed_using_first_feedback_r0 {u v a c F : BoolANF (Fin 8)}
    {M : Fin 8 → ZMod 2}
    (hu : u ∈ affSpace (Fin 8) ⊔ R4) (hv : v ∈ affSpace (Fin 8) ⊔ R4)
    (h4 : homogPart 4 (u * v) = 0)
    (h3 : highPart 3 (u * v) = wedge (linForm M) r0) (hh0 : wedge (linForm M) r0 ≠ 0)
    (ha : a ∈ affSpace (Fin 8) ⊔ R4) (hc : c ∈ affSpace (Fin 8) ⊔ R4)
    (hF : F ∈ affSpace (Fin 8) ⊔ T4) (hF2_not : quadPart F ∉ R4)
    (hUc : (u * v + a) * c = F) : False := by
  set U := u * v + a
  have huv_deg3 : u * v ∈ degLe (Fin 8) 3 := by
    have hdeg4 := mul_mem_degLe (mem_degLe_two_of_mem_aff_R4 hu) (mem_degLe_two_of_mem_aff_R4 hv)
    rw [mem_degLe_iff]; intro S hS
    by_cases h4s : S.card = 4
    · have := congr_arg (fun f : BoolANF (Fin 8) ↦ f.coeff S) h4
      simpa [homogPart_coeff, h4s] using this
    · exact (mem_degLe_iff.mp hdeg4) S (by omega)
  have hU_deg3 : U ∈ degLe (Fin 8) 3 :=
    Submodule.add_mem _ huv_deg3 (degLe_mono (by omega) (mem_degLe_two_of_mem_aff_R4 ha))
  have hU_high : homogPart 3 U = wedge (linForm M) r0 := by
    rw [map_add, ← highPart_three_eq_homogPart_three huv_deg3, h3]
    have ha3 : homogPart 3 a = 0 := by
      ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
      intro h3s; exact (mem_degLe_iff.mp (mem_degLe_two_of_mem_aff_R4 ha)) S (by omega)
    rw [ha3, add_zero]
  have hUF : U * F = F := by rw [← hUc, ← mul_assoc, mul_self]
  have hFc : F * c = F := by rw [← hUc, mul_assoc, mul_self]
  have hF_deg2 : F ∈ degLe (Fin 8) 2 := mem_degLe_two_of_mem_aff_T4 hF
  have hF2_T4 : quadPart F ∈ T4 := by
    rcases Submodule.mem_sup.mp hF with ⟨af, haf, tf, htf, rfl⟩
    rw [map_add, quadPart_eq_zero_of_mem_affSpace haf, zero_add,
      homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 htf)]
    exact htf
  -- Degree 5 of `U * F = F` places `quadPart F ∈ targetAnn (M ∧ r_0)`.
  have hF2_ann : quadPart F ∈ targetAnn (wedge (linForm M) r0) := by
    refine mem_targetAnn_iff.mpr ⟨hF2_T4, ?_⟩
    have htop := homogPart_mul_top (p := 3) (q := 2) hU_deg3 hF_deg2
    rw [hUF, hU_high] at htop
    rw [← htop]
    ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
    intro h5; exact (mem_degLe_iff.mp hF_deg2) S (by omega)
  -- Degree 4 of `F * c = F` gives `wedge (quadPart F) (quadPart c) = 0`.
  have hwFC : wedge (quadPart F) (quadPart c) = 0 := by
    have htop := homogPart_mul_top (p := 2) (q := 2) hF_deg2 (mem_degLe_two_of_mem_aff_R4 hc)
    rw [hFc] at htop
    rw [← htop]
    ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
    intro h4s; exact (mem_degLe_iff.mp hF_deg2) S (by omega)
  have hM : M ∉ P0 := fun h ↦ hh0 (linForm_wedge_r0_eq_zero_of_mem_P0 h)
  rcases wedge_tailAnn_R4_eq_zero hM hF2_ann hF2_not (quadPart_mem_R4_of_mem_aff_R4 hc) hwFC with
      hC0 | ⟨hc2, ε, hF2_eq⟩
  · -- `quadPart c = 0`, so `c ∈ Aff`; degree 3 of `F * c = F` forces `c = const`, contradiction!
    have hc_aff : c ∈ affSpace (Fin 8) := by
      rcases Submodule.mem_sup.mp hc with ⟨ac, hac, rc, hrc, rfl⟩
      rw [map_add, quadPart_eq_zero_of_mem_affSpace hac, zero_add,
        homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 (R4_le_T4 hrc))] at hC0
      rwa [hC0, add_zero]
    have hceq := eq_const_add_linForm_of_mem_affSpace hc_aff
    have hwFL : wedge (linForm c.linVec) (quadPart F) = 0 := by
      have htop := homogPart_mul_top (p := 2) (q := 1) hF_deg2 hc_aff
      rw [hFc, hceq, map_add, map_smul] at htop
      have h1_hom : homogPart 1 (1 : BoolANF (Fin 8)) = 0 := by
        ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
        intro h1s; rw [one_coeff, ite_eq_right (by intro h; simp [h] at h1s)]
      rw [h1_hom, smul_zero, zero_add,
        homogPart_eq_self_of_mem (linForm_mem_linSpace c.linVec)] at htop
      rw [wedge_comm, ← htop]
      ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
      intro h3s; exact (mem_degLe_iff.mp hF_deg2) S (by omega)
    have h4rk : 4 ≤ altRank (quadPart F) := by
      rcases mem_T4_iff.mp hF2_T4 with ⟨cf, hcf⟩
      rw [hcf] at hF2_not ⊢
      by_contra hlt
      have hrk1 : (hankelMatrix cf).rank ≤ 1 := by
        have := altRank_targetForm cf; omega
      rcases hankel_rank_le_one_of_rank hrk1 with rfl | rfl | rfl | rfl
      · exact hF2_not (by rw [targetForm_zero]; exact Submodule.zero_mem R4)
      · exact hF2_not (by rw [← r0_eq_targetForm]; exact r0_mem_R4)
      · exact hF2_not (by rw [← rInf_eq_targetForm]; exact rInf_mem_R4)
      · exact hF2_not (by rw [← r1_eq_targetForm]; exact r1_mem_R4)
    have hL0 : c.linVec = 0 :=
      eq_zero_of_wedge_linForm_eq_zero_of_four_le_altRank
        (mulTargetSpace_le_homogSpace 4 hF2_T4) h4rk hwFL
    rw [hL0, linForm_zero, add_zero] at hceq
    rcases zmod2_eq_zero_or_one (c.coeff ∅) with h0 | h1
    · rw [hceq, h0, zero_smul, mul_zero] at hUc
      rw [← hUc, map_zero] at hF2_not
      exact hF2_not (Submodule.zero_mem R4)
    · rw [hceq, h1, one_smul, mul_one] at hUc
      have hF3 : homogPart 3 F = 0 := by
        ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
        intro h3s; exact (mem_degLe_iff.mp hF_deg2) S (by omega)
      rw [← hUc, hU_high] at hF3
      exact hh0 hF3
  · -- `quadPart c = r0` and `quadPart F = E_1 + ε • E_0`: three-slice reduction (`eq:Qfeedback` +
    -- `eq:Lfeedback`) rules out all four `(λ₁, λ_∞)` pairs.
    obtain ⟨x_bad, y_bad, hgood⟩ := three_slice_c_form hF hF2_eq hc hc2 hFc
    obtain ⟨M', z, b, hb, _, huv_rep⟩ := exists_anchored_seed_rep hu hv h4 h3 hh0
    have hab : b + a ∈ affSpace (Fin 8) ⊔ R4 := Submodule.add_mem _ hb ha
    rcases Submodule.mem_sup.mp hab with ⟨ab_aff, hab_aff, ab_r, hab_r, hab_eq⟩
    rcases mem_R4_iff.mp hab_r with ⟨lam0, lam1, lamInf, hlam_eq⟩
    rcases Submodule.mem_sup.mp hF with ⟨aF, haF, tF, htF, hF_eq⟩
    have htF_eq : tF = E4 1 + ε • E4 0 := by
      rw [← hF_eq, map_add, quadPart_eq_zero_of_mem_affSpace haF, zero_add,
        homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 htF)] at hF2_eq
      exact hF2_eq
    have hU_eq : U = linForm M' * (linForm z + r0) + (ab_aff + ab_r) := by
      simp only [U, huv_rep, add_assoc, hab_eq]
    let m : Fin 6 → ZMod 2 := tailVec M'
    let n : Fin 6 → ZMod 2 := tailVec z
    have hslice_eq : ∀ x₀ y₀ : Bool, (x₀, y₀) ≠ (x_bad, y_bad) →
        slice0 x₀ y₀ U = slice0 x₀ y₀ F := fun x₀ y₀ hne ↦ by
      have := congr_arg (slice0 x₀ y₀) hUc
      rw [map_mul, hgood x₀ y₀ hne, mul_one] at this
      exact this
    -- Slice expansion of `U` and `F` on `Fin 6`.
    let αM : Bool → Bool → ZMod 2 := fun x₀ y₀ ↦
      (if x₀ then M' 0 else 0) + (if y₀ then M' 4 else 0)
    let αz : Bool → Bool → ZMod 2 := fun x₀ y₀ ↦
      (if x₀ then z 0 else 0) + (if y₀ then z 4 else 0) + (if x₀ && y₀ then 1 else 0)
    have hslice_U : ∀ x₀ y₀ : Bool,
        slice0 x₀ y₀ U =
          (αM x₀ y₀ • (1 : BoolANF (Fin 6)) + linForm m) *
            (αz x₀ y₀ • (1 : BoolANF (Fin 6)) + linForm n) +
          (slice0 x₀ y₀ ab_aff +
            lam0 • ((if x₀ && y₀ then (1 : ZMod 2) else 0) • (1 : BoolANF (Fin 6))) +
            lam1 • ((if x₀ && y₀ then (1 : ZMod 2) else 0) • (1 : BoolANF (Fin 6)) +
              (if x₀ then (1 : ZMod 2) else 0) • Bbar6 +
              (if y₀ then (1 : ZMod 2) else 0) • Abar6 + Abar6 * Bbar6) +
            lamInf • (var 2 * var 5)) := by
      intro x₀ y₀
      rw [hU_eq, map_add, map_mul, map_add, map_add, hlam_eq, map_add, map_add, map_smul, map_smul,
        map_smul, slice0_linForm, slice0_linForm, slice0_r0, slice0_r1, slice0_rInf]
      have hcomm : linForm (tailVec z) + 1 = 1 + linForm (tailVec z) := add_comm _ _
      cases x₀ <;> cases y₀ <;> simp [αM, αz, m, n, add_smul, add_assoc, hcomm]
    have hslice_F : ∀ x₀ y₀ : Bool,
        slice0 x₀ y₀ F =
          slice0 x₀ y₀ aF + (if y₀ then (1 : ZMod 2) else 0) • var 0 +
            (if x₀ then (1 : ZMod 2) else 0) • var 3 +
            ε • ((if x₀ && y₀ then (1 : ZMod 2) else 0) • (1 : BoolANF (Fin 6))) := by
      intro x₀ y₀
      rw [← hF_eq, htF_eq, map_add, map_add, map_smul, slice0_E4_1, ← r0_eq_E4_zero, slice0_r0]
      cases x₀ <;> cases y₀ <;> simp [add_assoc, add_comm, add_left_comm]
    let x_ok : Bool := !x_bad
    let y_ok : Bool := !y_bad
    have hok00 : (x_ok, y_ok) ≠ (x_bad, y_bad) := by
      intro h; cases x_bad <;> cases y_bad <;> simp [x_ok, y_ok] at h
    have hok10 : (!x_ok, y_ok) ≠ (x_bad, y_bad) := by
      intro h; cases x_bad <;> cases y_bad <;> simp [x_ok, y_ok] at h
    have hok01 : (x_ok, !y_ok) ≠ (x_bad, y_bad) := by
      intro h; cases x_bad <;> cases y_bad <;> simp [x_ok, y_ok] at h
    -- Helper: pair coefficient `{i, j}` (`i ≠ j`) of `slice0 x₀ y₀ U` and `slice0 x₀ y₀ F`.
    have hpair_eq : ∀ i j : Fin 6, i ≠ j →
        m i * n j + m j * n i =
          lam1 * (Abar6Vec i * Bbar6Vec j + Abar6Vec j * Bbar6Vec i) +
          lamInf * ((if i = 2 ∧ j = 5 then 1 else 0) + (if i = 5 ∧ j = 2 then 1 else 0)) := by
      intro i j hij
      have h00 := congr_arg (fun f : BoolANF (Fin 6) ↦ f.coeff {i, j}) (hslice_eq x_ok y_ok hok00)
      rw [hslice_U, hslice_F] at h00
      have hcard2 : ({i, j} : Finset (Fin 6)).card = 2 := Finset.card_pair hij
      have haff0 : ∀ f ∈ affSpace (Fin 6), f.coeff {i, j} = 0 := fun f hf ↦
        (mem_degLe_iff.mp hf) {i, j} (by omega)
      have hslice_aff : ∀ {x₀ y₀ : Bool} {g : BoolANF (Fin 8)}, g ∈ affSpace (Fin 8) →
          slice0 x₀ y₀ g ∈ affSpace (Fin 6) := fun hg ↦ by
        rw [slice0_mem_affSpace _ _ hg]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ one_mem_affSpace) (linForm_mem_affSpace _)
      have hF_rhs : (slice0 x_ok y_ok aF + (if y_ok then (1 : ZMod 2) else 0) • var 0 +
          (if x_ok then (1 : ZMod 2) else 0) • var 3 +
          ε • ((if x_ok && y_ok then (1 : ZMod 2) else 0) • (1 : BoolANF (Fin 6)))).coeff {i, j} =
          0 := by
        apply haff0
        exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
          (hslice_aff haF)
          (Submodule.smul_mem _ _ (var_mem_affSpace 0)))
          (Submodule.smul_mem _ _ (var_mem_affSpace 3)))
          (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ one_mem_affSpace))
      have hmn_pair : ((αM x_ok y_ok • (1 : BoolANF (Fin 6)) + linForm m) *
          (αz x_ok y_ok • (1 : BoolANF (Fin 6)) + linForm n)).coeff {i, j} =
          m i * n j + m j * n i := by
        have hq : quadPart ((αM x_ok y_ok • (1 : BoolANF (Fin 6)) + linForm m) *
            (αz x_ok y_ok • (1 : BoolANF (Fin 6)) + linForm n)) =
            wedge (linForm m) (linForm n) := by
          have h1 : αM x_ok y_ok • (1 : BoolANF (Fin 6)) + linForm m ∈ affSpace (Fin 6) :=
            Submodule.add_mem _ (Submodule.smul_mem _ _ one_mem_affSpace) (linForm_mem_affSpace m)
          have h2 : αz x_ok y_ok • (1 : BoolANF (Fin 6)) + linForm n ∈ affSpace (Fin 6) :=
            Submodule.add_mem _ (Submodule.smul_mem _ _ one_mem_affSpace) (linForm_mem_affSpace n)
          have ht := homogPart_mul_top (p := 1) (q := 1) h1 h2
          have h1_hom : homogPart 1 (1 : BoolANF (Fin 6)) = 0 := by
            ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
            intro h1s; rw [one_coeff, ite_eq_right (by intro h; simp [h] at h1s)]
          rw [map_add, map_smul, h1_hom, smul_zero, zero_add,
            homogPart_eq_self_of_mem (linForm_mem_linSpace m),
            map_add, map_smul, h1_hom, smul_zero, zero_add,
            homogPart_eq_self_of_mem (linForm_mem_linSpace n)] at ht
          exact ht
        have := congr_arg (fun f : BoolANF (Fin 6) ↦ f.coeff {i, j}) hq
        rw [homogPart_coeff, ite_eq_left hcard2, wedge_linForm_coeff m n hij] at this
        exact this
      have hAB_pair : (Abar6 * Bbar6).coeff {i, j} =
          Abar6Vec i * Bbar6Vec j + Abar6Vec j * Bbar6Vec i := by
        have hq : quadPart (Abar6 * Bbar6) = wedge (linForm Abar6Vec) (linForm Bbar6Vec) := by
          rw [Abar6_eq_linForm, Bbar6_eq_linForm]
          exact quadPart_mul_lin (linForm_mem_linSpace Abar6Vec) (linForm_mem_linSpace Bbar6Vec)
        have := congr_arg (fun f : BoolANF (Fin 6) ↦ f.coeff {i, j}) hq
        rw [homogPart_coeff, ite_eq_left hcard2, wedge_linForm_coeff Abar6Vec Bbar6Vec hij] at this
        exact this
      have hv25_pair : (var (2 : Fin 6) * var 5).coeff {i, j} =
          (if i = 2 ∧ j = 5 then 1 else 0) + (if i = 5 ∧ j = 2 then 1 else 0) := by
        rw [← monomial_pair_eq_var_mul_var, monomial_coeff]
        by_cases h1 : i = 2 ∧ j = 5
        · rcases h1 with ⟨rfl, rfl⟩; simp
        · by_cases h2 : i = 5 ∧ j = 2
          · rcases h2 with ⟨rfl, rfl⟩; simp [Finset.pair_comm]
          · have hne : ({i, j} : Finset (Fin 6)) ≠ {2, 5} := by
              intro heq
              have hi : i ∈ ({2, 5} : Finset (Fin 6)) := heq ▸ Finset.mem_insert_self _ _
              have hj : j ∈ ({2, 5} : Finset (Fin 6)) :=
                heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
              rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
              · exact hij rfl
              · exact h1 ⟨rfl, rfl⟩
              · exact h2 ⟨rfl, rfl⟩
              · exact hij rfl
            simp [h1, h2, hne]
      have haff_rest : (slice0 x_ok y_ok ab_aff +
          lam0 • ((if x_ok && y_ok then (1 : ZMod 2) else 0) • (1 : BoolANF (Fin 6)))).coeff
            {i, j} = 0 :=
        haff0 _ (Submodule.add_mem _ (hslice_aff hab_aff)
          (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ one_mem_affSpace)))
      have haff_r1 : ((if x_ok && y_ok then (1 : ZMod 2) else 0) • (1 : BoolANF (Fin 6)) +
          (if x_ok then (1 : ZMod 2) else 0) • Bbar6 +
          (if y_ok then (1 : ZMod 2) else 0) • Abar6).coeff {i, j} = 0 := by
        rw [Abar6_eq_linForm, Bbar6_eq_linForm]
        exact haff0 _ (Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ one_mem_affSpace)
          (Submodule.smul_mem _ _ (linForm_mem_affSpace Bbar6Vec)))
          (Submodule.smul_mem _ _ (linForm_mem_affSpace Abar6Vec)))
      rw [hF_rhs] at h00
      simp only [add_coeff, smul_coeff, hmn_pair, haff_rest, haff_r1, hAB_pair, hv25_pair,
        zero_add] at h00
      exact (zmod2_eq_of_add_eq_zero' h00)
    -- Linear coordinate `{k}` of `slice0 x₀ y₀ U` and `slice0 x₀ y₀ F`.
    have hlin_U : ∀ (x₀ y₀ : Bool) (k : Fin 6),
        (slice0 x₀ y₀ U).coeff {k} =
          αM x₀ y₀ * n k + αz x₀ y₀ * m k + m k * n k +
          ab_aff.linVec (tailIdx k) +
          lam1 * ((if x₀ then Bbar6Vec k else 0) + (if y₀ then Abar6Vec k else 0)) := by
      intro x₀ y₀ k
      rw [hslice_U]
      have hlin_mul_sing : ∀ (u v : Fin 6 → ZMod 2),
          (linForm u * linForm v).coeff {k} = u k * v k := fun u v ↦ by
        rw [mul_coeff, Finset.sum_eq_single ({k} : Finset (Fin 6))]
        · rw [linForm_coeff_singleton, Finset.sdiff_self]
          simp_rw [Finset.empty_union]
          rw [Finset.sum_eq_single ({k} : Finset (Fin 6))]
          · exact congr_arg (u k * ·) (linForm_coeff_singleton v k)
          · intro W hW hWne
            rcases Finset.subset_singleton_iff.mp (Finset.mem_powerset.mp hW) with rfl | rfl
            · exact linForm_coeff_of_card_ne_one v (by decide)
            · exact absurd rfl hWne
          · intro hnot; exact absurd (Finset.mem_powerset.mpr Subset.rfl) hnot
        · intro T hT hTne
          rcases Finset.subset_singleton_iff.mp (Finset.mem_powerset.mp hT) with rfl | rfl
          · rw [linForm_coeff_of_card_ne_one u (by decide), zero_mul]
          · exact absurd rfl hTne
        · intro hnot; exact absurd (Finset.mem_powerset.mpr Subset.rfl) hnot
      have h1 : ((αM x₀ y₀ • (1 : BoolANF (Fin 6)) + linForm m) *
          (αz x₀ y₀ • (1 : BoolANF (Fin 6)) + linForm n)).coeff {k} =
          αM x₀ y₀ * n k + αz x₀ y₀ * m k + m k * n k := by
        have hlin_mul : (linForm m * linForm n).coeff {k} = m k * n k := hlin_mul_sing m n
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
          add_coeff, smul_coeff, one_coeff, linForm_coeff_singleton, hlin_mul]
        have hne : ({k} : Finset (Fin 6)) ≠ ∅ := Finset.singleton_ne_empty k
        simp [hne]; ring
      have h2 : (slice0 x₀ y₀ ab_aff).coeff {k} = ab_aff.linVec (tailIdx k) := by
        rw [slice0_mem_affSpace x₀ y₀ hab_aff, add_coeff, smul_coeff, one_coeff,
          ite_eq_right (Finset.singleton_ne_empty k), mul_zero, zero_add, linForm_coeff_singleton]
        rfl
      have hAB1 : (Abar6 * Bbar6).coeff {k} = 0 := by
        rw [Abar6_eq_linForm, Bbar6_eq_linForm, hlin_mul_sing]
        fin_cases k <;> decide
      have hv25_1 : (var (2 : Fin 6) * var 5).coeff {k} = 0 := by
        rw [← monomial_pair_eq_var_mul_var, monomial_coeff]
        have hne : ({k} : Finset (Fin 6)) ≠ {2, 5} := fun h ↦ by
          have := congr_arg Finset.card h; simp at this
        simp [hne]
      have h1ne : ({k} : Finset (Fin 6)) ≠ ∅ := Finset.singleton_ne_empty k
      simp only [add_coeff, smul_coeff, h1, h2, one_coeff, h1ne, ↓reduceIte, mul_zero, zero_add,
        add_zero, hAB1, hv25_1]
      rw [Abar6_eq_linForm, Bbar6_eq_linForm]
      cases x₀ <;> cases y₀ <;> simp [linForm_coeff_singleton] <;> ring
    have hlin_F : ∀ (x₀ y₀ : Bool) (k : Fin 6),
        (slice0 x₀ y₀ F).coeff {k} =
          aF.linVec (tailIdx k) + (if y₀ then (if k = 0 then 1 else 0) else 0) +
            (if x₀ then (if k = 3 then 1 else 0) else 0) := by
      intro x₀ y₀ k
      rw [hslice_F, slice0_mem_affSpace x₀ y₀ haF]
      have h1ne : ({k} : Finset (Fin 6)) ≠ ∅ := Finset.singleton_ne_empty k
      simp only [add_coeff, smul_coeff, one_coeff, h1ne, ↓reduceIte, mul_zero, zero_add, add_zero,
        linForm_coeff_singleton, var_coeff, Finset.singleton_inj, tailVec_apply]
      cases x₀ <;> cases y₀ <;> simp
    -- Subtract slices `(!x_ok, y_ok)` and `(x_ok, y_ok)` (`Δx = 1, Δy = 0`) → `(L₁)`.
    let μ₁ : ZMod 2 := M' 0
    let ν₁ : ZMod 2 := z 0 + (if y_ok then 1 else 0)
    let μ₂ : ZMod 2 := M' 4
    let ν₂ : ZMod 2 := z 4 + (if x_ok then 1 else 0)
    have hL1 : ∀ k : Fin 6,
        μ₁ * n k + ν₁ * m k + lam1 * Bbar6Vec k = if k = 3 then 1 else 0 := by
      intro k
      have e1 := congr_arg (fun f : BoolANF (Fin 6) ↦ f.coeff {k}) (hslice_eq x_ok y_ok hok00)
      have e2 := congr_arg (fun f : BoolANF (Fin 6) ↦ f.coeff {k}) (hslice_eq (!x_ok) y_ok hok10)
      rw [hlin_U, hlin_F] at e1 e2
      have hsum : (αM x_ok y_ok * n k + αz x_ok y_ok * m k + m k * n k +
            ab_aff.linVec (tailIdx k) +
            lam1 * ((if x_ok then Bbar6Vec k else 0) + (if y_ok then Abar6Vec k else 0))) +
          (αM (!x_ok) y_ok * n k + αz (!x_ok) y_ok * m k + m k * n k +
            ab_aff.linVec (tailIdx k) +
            lam1 * ((if !x_ok then Bbar6Vec k else 0) + (if y_ok then Abar6Vec k else 0))) =
          (aF.linVec (tailIdx k) + (if y_ok then (if k = 0 then 1 else 0) else 0) +
            (if x_ok then (if k = 3 then 1 else 0) else 0)) +
          (aF.linVec (tailIdx k) + (if y_ok then (if k = 0 then 1 else 0) else 0) +
            (if !x_ok then (if k = 3 then 1 else 0) else 0)) := congr_arg₂ (· + ·) e1 e2
      have h2 : (2 : ZMod 2) = 0 := by decide
      dsimp only [αM, αz, μ₁, ν₁] at hsum ⊢
      generalize x_ok = bx at hsum ⊢
      generalize y_ok = by_ at hsum ⊢
      cases bx <;> cases by_ <;>
        (simp at hsum ⊢; ring_nf at hsum ⊢; simp [h2] at hsum ⊢; linear_combination hsum)
    have hL2 : ∀ k : Fin 6,
        μ₂ * n k + ν₂ * m k + lam1 * Abar6Vec k = if k = 0 then 1 else 0 := by
      intro k
      have e1 := congr_arg (fun f : BoolANF (Fin 6) ↦ f.coeff {k}) (hslice_eq x_ok y_ok hok00)
      have e2 := congr_arg (fun f : BoolANF (Fin 6) ↦ f.coeff {k}) (hslice_eq x_ok (!y_ok) hok01)
      rw [hlin_U, hlin_F] at e1 e2
      have hsum : (αM x_ok y_ok * n k + αz x_ok y_ok * m k + m k * n k +
            ab_aff.linVec (tailIdx k) +
            lam1 * ((if x_ok then Bbar6Vec k else 0) + (if y_ok then Abar6Vec k else 0))) +
          (αM x_ok (!y_ok) * n k + αz x_ok (!y_ok) * m k + m k * n k +
            ab_aff.linVec (tailIdx k) +
            lam1 * ((if x_ok then Bbar6Vec k else 0) + (if !y_ok then Abar6Vec k else 0))) =
          (aF.linVec (tailIdx k) + (if y_ok then (if k = 0 then 1 else 0) else 0) +
            (if x_ok then (if k = 3 then 1 else 0) else 0)) +
          (aF.linVec (tailIdx k) + (if !y_ok then (if k = 0 then 1 else 0) else 0) +
            (if x_ok then (if k = 3 then 1 else 0) else 0)) := congr_arg₂ (· + ·) e1 e2
      have h2 : (2 : ZMod 2) = 0 := by decide
      dsimp only [αM, αz, μ₂, ν₂] at hsum ⊢
      generalize x_ok = bx at hsum ⊢
      generalize y_ok = by_ at hsum ⊢
      cases bx <;> cases by_ <;>
        (simp at hsum ⊢; ring_nf at hsum ⊢; simp [h2] at hsum ⊢; linear_combination hsum)
    -- Kill all four cases of `(lam1, lamInf)`.
    have h2 : (2 : ZMod 2) = 0 := by decide
    rcases zmod2_eq_zero_or_one lam1 with hlam1 | hlam1 <;>
      rcases zmod2_eq_zero_or_one lamInf with hlamInf | hlamInf
    · -- `(0, 0)`: `2 × 2` determinant on `{0, 3}` gives `1 = 0`.
      have hp03 : m 0 * n 3 + m 3 * n 0 = 0 := by
        simpa [hlam1, hlamInf] using hpair_eq 0 3 (by decide)
      have e10 : μ₁ * n 0 + ν₁ * m 0 = 0 := by simpa [hlam1] using hL1 0
      have e13 : μ₁ * n 3 + ν₁ * m 3 = 1 := by simpa [hlam1] using hL1 3
      have e20 : μ₂ * n 0 + ν₂ * m 0 = 1 := by simpa [hlam1] using hL2 0
      have e23 : μ₂ * n 3 + ν₂ * m 3 = 0 := by simpa [hlam1] using hL2 3
      have h10 : (1 : ZMod 2) = 0 := by
        calc (1 : ZMod 2)
            = (μ₁ * n 3 + ν₁ * m 3) * (μ₂ * n 0 + ν₂ * m 0) +
              (μ₁ * n 0 + ν₁ * m 0) * (μ₂ * n 3 + ν₂ * m 3) := by rw [e13, e20, e10, e23]; decide
          _ = (μ₁ * ν₂ + ν₁ * μ₂) * (m 0 * n 3 + m 3 * n 0) +
              (2 : ZMod 2) * (μ₁ * μ₂ * n 0 * n 3 + ν₁ * ν₂ * m 0 * m 3) := by ring
          _ = 0 := by rw [hp03, h2]; ring
      exact absurd h10 (by decide)
    · -- `(0, 1)`: `m 0 = n 0 = 0`, contradicting `(L₂)` at `0`.
      have hp25 : m 2 * n 5 + m 5 * n 2 = 1 := by
        simpa [hlam1, hlamInf] using hpair_eq 2 5 (by decide)
      have hp02 : m 0 * n 2 + m 2 * n 0 = 0 := by
        simpa [hlam1, hlamInf] using hpair_eq 0 2 (by decide)
      have hp05 : m 0 * n 5 + m 5 * n 0 = 0 := by
        simpa [hlam1, hlamInf] using hpair_eq 0 5 (by decide)
      have e20 : μ₂ * n 0 + ν₂ * m 0 = 1 := by simpa [hlam1] using hL2 0
      have hm0 : m 0 = 0 := by
        calc m 0 = m 0 * (m 2 * n 5 + m 5 * n 2) := by rw [hp25, mul_one]
          _ = m 2 * (m 0 * n 5 + m 5 * n 0) + m 5 * (m 0 * n 2 + m 2 * n 0) -
              (2 : ZMod 2) * (m 2 * m 5 * n 0) := by ring
          _ = 0 := by rw [hp05, hp02, h2]; ring
      have hn0 : n 0 = 0 := by
        calc n 0 = n 0 * (m 2 * n 5 + m 5 * n 2) := by rw [hp25, mul_one]
          _ = n 2 * (m 0 * n 5 + m 5 * n 0) + n 5 * (m 0 * n 2 + m 2 * n 0) -
              (2 : ZMod 2) * (m 0 * n 2 * n 5) := by ring
          _ = 0 := by rw [hp05, hp02, h2]; ring
      rw [hm0, hn0] at e20; simp at e20
    · -- `(1, 0)`: `m 0 + m 1 = 0` and `n 0 + n 1 = 0`, contradicting `(L₂)` at `0 + 1`.
      have hp03 : m 0 * n 3 + m 3 * n 0 = 1 := by
        simpa [hlam1, hlamInf, Abar6Vec_apply, Bbar6Vec_apply] using hpair_eq 0 3 (by decide)
      have hp13 : m 1 * n 3 + m 3 * n 1 = 1 := by
        simpa [hlam1, hlamInf, Abar6Vec_apply, Bbar6Vec_apply] using hpair_eq 1 3 (by decide)
      have hp01 : m 0 * n 1 + m 1 * n 0 = 0 := by
        simpa [hlam1, hlamInf, Abar6Vec_apply, Bbar6Vec_apply] using hpair_eq 0 1 (by decide)
      have e20 : μ₂ * n 0 + ν₂ * m 0 + 1 = 1 := by
        simpa [hlam1, Abar6Vec_apply] using hL2 0
      have e21 : μ₂ * n 1 + ν₂ * m 1 + 1 = 0 := by
        simpa [hlam1, Abar6Vec_apply] using hL2 1
      have hsum3 : (m 0 + m 1) * n 3 + m 3 * (n 0 + n 1) = 0 := by
        linear_combination hp03 + hp13 + h2
      have hsum0 : (m 0 + m 1) * n 0 + m 0 * (n 0 + n 1) = 0 := by
        linear_combination hp01 + (m 0 * n 0) * h2
      have hm01 : m 0 + m 1 = 0 := by
        calc m 0 + m 1 = (m 0 + m 1) * (m 0 * n 3 + m 3 * n 0) := by rw [hp03, mul_one]
          _ = m 0 * ((m 0 + m 1) * n 3 + m 3 * (n 0 + n 1)) +
              m 3 * ((m 0 + m 1) * n 0 + m 0 * (n 0 + n 1)) -
              (2 : ZMod 2) * (m 0 * m 3 * (n 0 + n 1)) := by ring
          _ = 0 := by rw [hsum3, hsum0, h2]; ring
      have hn01 : n 0 + n 1 = 0 := by
        calc n 0 + n 1 = (n 0 + n 1) * (m 0 * n 3 + m 3 * n 0) := by rw [hp03, mul_one]
          _ = n 0 * ((m 0 + m 1) * n 3 + m 3 * (n 0 + n 1)) +
              n 3 * ((m 0 + m 1) * n 0 + m 0 * (n 0 + n 1)) -
              (2 : ZMod 2) * (n 0 * n 3 * (m 0 + m 1)) := by ring
          _ = 0 := by rw [hsum3, hsum0, h2]; ring
      have h10 : (1 : ZMod 2) = 0 := by
        linear_combination e20 + e21 - μ₂ * hn01 - ν₂ * hm01
      exact absurd h10 (by decide)
    · -- `(1, 1)`: Plücker relation on `{0, 2, 3, 5}` gives `1 = 0`.
      have hp03 : m 0 * n 3 + m 3 * n 0 = 1 := by
        simpa [hlam1, hlamInf, Abar6Vec_apply, Bbar6Vec_apply] using hpair_eq 0 3 (by decide)
      have hp25 : m 2 * n 5 + m 5 * n 2 = 0 := by
        simpa [hlam1, hlamInf, Abar6Vec_apply, Bbar6Vec_apply, CharTwo.add_self_eq_zero] using
          hpair_eq 2 5 (by decide)
      have hp05 : m 0 * n 5 + m 5 * n 0 = 1 := by
        simpa [hlam1, hlamInf, Abar6Vec_apply, Bbar6Vec_apply] using hpair_eq 0 5 (by decide)
      have hp23 : m 2 * n 3 + m 3 * n 2 = 1 := by
        simpa [hlam1, hlamInf, Abar6Vec_apply, Bbar6Vec_apply] using hpair_eq 2 3 (by decide)
      have hp02 : m 0 * n 2 + m 2 * n 0 = 0 := by
        simpa [hlam1, hlamInf, Abar6Vec_apply, Bbar6Vec_apply] using hpair_eq 0 2 (by decide)
      have hp35 : m 3 * n 5 + m 5 * n 3 = 0 := by
        simpa [hlam1, hlamInf, Abar6Vec_apply, Bbar6Vec_apply] using hpair_eq 3 5 (by decide)
      have hplucker : (m 0 * n 3 + m 3 * n 0) * (m 2 * n 5 + m 5 * n 2) +
          (m 0 * n 5 + m 5 * n 0) * (m 2 * n 3 + m 3 * n 2) +
          (m 0 * n 2 + m 2 * n 0) * (m 3 * n 5 + m 5 * n 3) = 0 := by
        calc _ = (2 : ZMod 2) * (m 0 * m 2 * n 3 * n 5 + m 0 * m 3 * n 2 * n 5 +
              m 0 * m 5 * n 2 * n 3 + m 2 * m 3 * n 0 * n 5 + m 2 * m 5 * n 0 * n 3 +
              m 3 * m 5 * n 0 * n 2) := by ring
          _ = 0 := by rw [h2, zero_mul]
      rw [hp03, hp25, hp05, hp23, hp02, hp35] at hplucker
      exact absurd hplucker (by decide)

/-- **Proposition `prop:nogfirst`** (*no `g`-using first feedback*):
if `g = u * v` (`u, v ∈ Aff + R4`) has zero quartic part and nonzero cubic part, then any useful
gate five `(p * q)` over `V_4 = (Aff + R4) ⊔ ⟨g⟩` must be low--low: both `p` and `q` lie in
`Aff + R4`. -/
theorem no_seed_using_first_feedback {u v : BoolANF (Fin 8)}
    (hu : u ∈ affSpace (Fin 8) ⊔ R4) (hv : v ∈ affSpace (Fin 8) ⊔ R4)
    (h4 : homogPart 4 (u * v) = 0) (h3 : highPart 3 (u * v) ≠ 0)
    {p q : BoolANF (Fin 8)}
    (hp : p ∈ (affSpace (Fin 8) ⊔ R4) ⊔ Submodule.span (ZMod 2) {u * v})
    (hq : q ∈ (affSpace (Fin 8) ⊔ R4) ⊔ Submodule.span (ZMod 2) {u * v})
    (huse : IsUsefulExt T4 ((affSpace (Fin 8) ⊔ R4) ⊔ Submodule.span (ZMod 2) {u * v}) (p * q)) :
    p ∈ affSpace (Fin 8) ⊔ R4 ∧ q ∈ affSpace (Fin 8) ⊔ R4 := by
  set g := u * v
  set V4 := (affSpace (Fin 8) ⊔ R4) ⊔ Submodule.span (ZMod 2) {g}
  have hAffV4 : affSpace (Fin 8) ≤ V4 := le_sup_left.trans le_sup_left
  by_contra hnot
  rcases Submodule.mem_sup.mp hp with ⟨a', ha', zg, hzg, rfl⟩
  rcases Submodule.mem_sup.mp hq with ⟨b', hb', wg, hwg, rfl⟩
  rw [Submodule.mem_span_singleton] at hzg hwg
  obtain ⟨α, rfl⟩ := hzg
  obtain ⟨β, rfl⟩ := hwg
  have hnot00 : ¬ (α = 0 ∧ β = 0) := by
    rintro ⟨hα, hβ⟩
    simp only [hα, hβ, zero_smul, add_zero] at hnot
    exact hnot ⟨ha', hb'⟩
  -- Normalize to a single `g`-containing factor `(g + a) * c` with `a, c ∈ Aff + R4`.
  have hex_one : ∃ a c : BoolANF (Fin 8), a ∈ affSpace (Fin 8) ⊔ R4 ∧ c ∈ affSpace (Fin 8) ⊔ R4 ∧
      IsUsefulExt T4 V4 ((g + a) * c) := by
    rcases zmod2_eq_zero_or_one α with rfl | rfl <;> rcases zmod2_eq_zero_or_one β with rfl | rfl
    · exact absurd ⟨rfl, rfl⟩ hnot00
    · refine ⟨b', a', hb', ha', ?_⟩
      simpa [mul_comm, add_comm] using huse
    · refine ⟨a', b', ha', hb', ?_⟩
      simpa [add_comm] using huse
    · refine ⟨a', a' + b', ha', Submodule.add_mem _ ha' hb', ?_⟩
      rw [isUsefulExt_iff_exists_target hAffV4] at huse ⊢
      rcases huse with ⟨t, htT, htnot, w, hwV, hEq⟩
      have hga : g + a' ∈ V4 := Submodule.add_mem _
        (Submodule.mem_sup_right (Submodule.subset_span rfl)) (Submodule.mem_sup_left ha')
      refine ⟨t, htT, htnot, w + (g + a'), Submodule.add_mem _ hwV hga, ?_⟩
      have hmul : (g + a') * (a' + b') + (g + a') =
          (a' + (1 : ZMod 2) • g) * (b' + (1 : ZMod 2) • g) := by
        have hsq : (g + a') * (g + a') = g + a' := mul_self _
        calc (g + a') * (a' + b') + (g + a')
            = (g + a') * (a' + b') + (g + a') * (g + a') := by rw [hsq]
          _ = (g + a') * ((a' + b') + (g + a')) := by rw [← mul_add]
          _ = (a' + (1 : ZMod 2) • g) * (b' + (1 : ZMod 2) • g) := by
              rw [one_smul, add_comm a' g, add_comm b' g]
              congr 1
              calc (a' + b') + (g + a') = (a' + a') + (g + b') := by abel
                _ = g + b' := by rw [add_self, zero_add]
      rw [← hEq]; calc (g + a') * (a' + b') + (w + (g + a'))
          = ((g + a') * (a' + b') + (g + a')) + w := by abel
        _ = _ := by rw [hmul]
  obtain ⟨a, c, ha, hc, huse1⟩ := hex_one
  -- Toggle `c` by `1` if needed so `F = (g + a) * c ∈ Aff + T4` with `quadPart F ∉ R4`.
  obtain ⟨c', hc', F, hF, hF2_not, hUc⟩ : ∃ c' ∈ affSpace (Fin 8) ⊔ R4, ∃ F ∈ affSpace (Fin 8) ⊔ T4,
      quadPart F ∉ R4 ∧ (g + a) * c' = F := by
    rcases (isUsefulExt_iff_exists_target hAffV4 _).mp huse1 with ⟨t, htT, htnot, w, hwV, hEq⟩
    rcases Submodule.mem_sup.mp hwV with ⟨d, hd, wg', hwg', rfl⟩
    rw [Submodule.mem_span_singleton] at hwg'
    obtain ⟨γ, rfl⟩ := hwg'
    have hR4_le_V4 : R4 ≤ V4 := le_sup_right.trans le_sup_left
    rcases zmod2_eq_zero_or_one γ with rfl | rfl
    · simp only [zero_smul, add_zero] at hEq
      have hF_eq : (g + a) * c = d + t := by
        calc (g + a) * c = ((g + a) * c + d) + d := by rw [add_assoc, add_self, add_zero]
          _ = d + t := by rw [hEq, add_comm]
      refine ⟨c, hc, d + t, Submodule.add_mem _ ((sup_le_sup_left R4_le_T4 _) hd)
        (Submodule.mem_sup_right htT), ?_, hF_eq⟩
      intro hqR
      rw [map_add, homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 htT)] at hqR
      have htR : t ∈ R4 := by
        have hsum := Submodule.add_mem _ hqR (quadPart_mem_R4_of_mem_aff_R4 hd)
        have hcancel : (quadPart d + t) + quadPart d = t := by
          calc (quadPart d + t) + quadPart d = (quadPart d + quadPart d) + t := by abel
            _ = t := by rw [add_self, zero_add]
        exact hcancel ▸ hsum
      exact htnot (hR4_le_V4 htR)
    · simp only [one_smul] at hEq
      have hF_eq : (g + a) * (c + 1) = (d + a) + t := by
        calc (g + a) * (c + 1) = ((g + a) * c + (d + g)) + (d + a) := by
              rw [mul_add, mul_one]
              calc (g + a) * c + (g + a)
                  = (g + a) * c + ((d + d) + (g + a)) := by rw [add_self, zero_add]
                _ = ((g + a) * c + (d + g)) + (d + a) := by abel
          _ = (d + a) + t := by rw [hEq, add_comm]
      have hda : d + a ∈ affSpace (Fin 8) ⊔ R4 := Submodule.add_mem _ hd ha
      refine ⟨c + 1, Submodule.add_mem _ hc (Submodule.mem_sup_left one_mem_affSpace), (d + a) + t,
        Submodule.add_mem _ ((sup_le_sup_left R4_le_T4 _) hda) (Submodule.mem_sup_right htT),
        ?_, hF_eq⟩
      intro hqR
      rw [map_add, homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 htT)] at hqR
      have htR : t ∈ R4 := by
        have hsum := Submodule.add_mem _ hqR (quadPart_mem_R4_of_mem_aff_R4 hda)
        have hcancel : (quadPart (d + a) + t) + quadPart (d + a) = t := by
          calc (quadPart (d + a) + t) + quadPart (d + a)
              = (quadPart (d + a) + quadPart (d + a)) + t := by abel
            _ = t := by rw [add_self, zero_add]
        exact hcancel ▸ hsum
      exact htnot (hR4_le_V4 htR)
  -- Use `low_product_normal_form` + `annihilator_dichotomy` to anchor `highPart 3 g` at a single
  -- rational place, then apply `id`, `swap01Aut`, or `swap0InfAut` to invoke `_r0`.
  have hg_deg3 : g ∈ degLe (Fin 8) 3 := by
    have hdeg4 := mul_mem_degLe (mem_degLe_two_of_mem_aff_R4 hu) (mem_degLe_two_of_mem_aff_R4 hv)
    rw [mem_degLe_iff]; intro S hS
    by_cases h4s : S.card = 4
    · have := congr_arg (fun f : BoolANF (Fin 8) ↦ f.coeff S) h4
      simpa [homogPart_coeff, h4s] using this
    · exact (mem_degLe_iff.mp hdeg4) S (by omega)
  have h3ne : homogPart 3 g ≠ 0 := by rw [← highPart_three_eq_homogPart_three hg_deg3]; exact h3
  obtain ⟨G, hG, hG0, N, _, _, hhigh, _⟩ := low_product_normal_form hu hv h4 h3ne
  have hhh0 : wedge (linForm N) G ≠ 0 := hhigh ▸ h3
  -- `quadPart F ∈ targetAnn (highPart 3 g) \ R4`.
  have hF2_ann : quadPart F ∈ targetAnn (wedge (linForm N) G) := by
    have hF_deg2 : F ∈ degLe (Fin 8) 2 := mem_degLe_two_of_mem_aff_T4 hF
    have hU_deg3 : g + a ∈ degLe (Fin 8) 3 :=
      Submodule.add_mem _ hg_deg3 (degLe_mono (by omega) (mem_degLe_two_of_mem_aff_R4 ha))
    have hUF : (g + a) * F = F := by rw [← hUc, ← mul_assoc, mul_self]
    have hF2_T4 : quadPart F ∈ T4 := by
      rcases Submodule.mem_sup.mp hF with ⟨af, haf, tf, htf, rfl⟩
      rw [map_add, quadPart_eq_zero_of_mem_affSpace haf, zero_add,
        homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 htf)]
      exact htf
    refine mem_targetAnn_iff.mpr ⟨hF2_T4, ?_⟩
    have htop := homogPart_mul_top (p := 3) (q := 2) hU_deg3 hF_deg2
    have ha3 : homogPart 3 a = 0 := by
      ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
      intro h3s; exact (mem_degLe_iff.mp (mem_degLe_two_of_mem_aff_R4 ha)) S (by omega)
    rw [hUF, map_add, ha3, add_zero, ← highPart_three_eq_homogPart_three hg_deg3, hhigh] at htop
    rw [← htop]
    ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
    intro h5; exact (mem_degLe_iff.mp hF_deg2) S (by omega)
  obtain ⟨⟨M, hM_cases⟩, _⟩ := annihilator_dichotomy hG hG0 hhh0 ⟨quadPart F, hF2_ann, hF2_not⟩
  -- Transport helper for involutive `linAut e` sending `r_θ ↦ r_0`.
  have htransport : ∀ (e : (Fin 8 → ZMod 2) ≃ₗ[ZMod 2] (Fin 8 → ZMod 2))
      (he_inv : ∀ f, linAut e (linAut e f) = f)
      (heAff : ∀ f ∈ affSpace (Fin 8), linAut e f ∈ affSpace (Fin 8))
      (heR4 : ∀ f ∈ R4, linAut e f ∈ R4)
      (heT4 : ∀ f ∈ T4, linAut e f ∈ T4)
      (q : BoolANF (Fin 8)) (hq : q ∈ R4) (heq : linAut e q = r0),
      highPart 3 g = wedge (linForm M) q → False := by
    intro e he_inv heAff heR4 heT4 q hq heq hhigh_q
    have heAffR : ∀ f ∈ affSpace (Fin 8) ⊔ R4, linAut e f ∈ affSpace (Fin 8) ⊔ R4 := fun f hf ↦ by
      rcases Submodule.mem_sup.mp hf with ⟨x, hx, y, hy, rfl⟩
      rw [map_add]; exact Submodule.add_mem_sup (heAff x hx) (heR4 y hy)
    have heAffT : ∀ f ∈ affSpace (Fin 8) ⊔ T4, linAut e f ∈ affSpace (Fin 8) ⊔ T4 := fun f hf ↦ by
      rcases Submodule.mem_sup.mp hf with ⟨x, hx, y, hy, rfl⟩
      rw [map_add]; exact Submodule.add_mem_sup (heAff x hx) (heT4 y hy)
    obtain ⟨M', hM'⟩ := linAut_mem_linSpace e M
    have hdeg2_diff : g + wedge (linForm M) q ∈ degLe (Fin 8) 2 := by
      rw [mem_degLe_iff]; intro S hS
      by_cases h3s : S.card = 3
      · have h1 := congr_arg (fun f : BoolANF (Fin 8) ↦ f.coeff S)
          ((highPart_three_eq_homogPart_three hg_deg3).symm.trans hhigh_q)
        rw [homogPart_coeff, ite_eq_left h3s] at h1
        rw [add_coeff, h1, CharTwo.add_self_eq_zero]
      · rw [add_coeff, (mem_degLe_iff.mp hg_deg3) S (by omega),
          (mem_homogSpace_iff.mp (wedge_mem_homogSpace (linForm_mem_linSpace M)
            (mulTargetSpace_le_homogSpace 4 (R4_le_T4 hq)))) S h3s, add_zero]
    obtain ⟨M'', hM'', hwedge_diff⟩ :=
      linAut_wedge_linForm_T4 e M (R4_le_T4 hq) (heq ▸ R4_le_T4 r0_mem_R4)
    have hMM : M'' = M' := linForm_injective (hM''.symm.trans hM')
    rw [hMM, heq] at hwedge_diff
    have hdeg2_img : linAut e u * linAut e v + wedge (linForm M') r0 ∈ degLe (Fin 8) 2 := by
      have h1 := linAut_mem_degLe e hdeg2_diff
      rw [map_add, map_mul] at h1
      have hsum := Submodule.add_mem _ h1 hwedge_diff
      have hcancel : (linAut e u * linAut e v + linAut e (wedge (linForm M) q)) +
          (linAut e (wedge (linForm M) q) + wedge (linForm M') r0) =
          linAut e u * linAut e v + wedge (linForm M') r0 := by
        calc _ = linAut e u * linAut e v +
              (linAut e (wedge (linForm M) q) + linAut e (wedge (linForm M) q)) +
              wedge (linForm M') r0 := by abel
          _ = _ := by rw [add_self, add_zero]
      rwa [hcancel] at hsum
    have himg_deg3 : linAut e u * linAut e v ∈ degLe (Fin 8) 3 := by
      rw [← map_mul]; exact linAut_mem_degLe e hg_deg3
    have h4' : homogPart 4 (linAut e u * linAut e v) = 0 := by
      ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
      intro h4s; exact (mem_degLe_iff.mp himg_deg3) S (by omega)
    have h3' : highPart 3 (linAut e u * linAut e v) = wedge (linForm M') r0 := by
      rw [highPart_three_eq_homogPart_three himg_deg3]
      have h0 : homogPart 3 (linAut e u * linAut e v + wedge (linForm M') r0) = 0 := by
        ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
        intro h3s; exact (mem_degLe_iff.mp hdeg2_img) S (by omega)
      rw [map_add, homogPart_eq_self_of_mem (wedge_mem_homogSpace (linForm_mem_linSpace M')
        (mulTargetSpace_le_homogSpace 4 (R4_le_T4 r0_mem_R4)))] at h0
      exact zmod2_eq_of_add_eq_zero_anf h0
    have hh0' : wedge (linForm M') r0 ≠ 0 := fun h0 ↦
      (hhigh_q ▸ h3) ((linAut_wedge_eq_zero_iff e he_inv (R4_le_T4 hq)
        (heq ▸ R4_le_T4 r0_mem_R4) hM').mp (heq.symm ▸ h0))
    have hF2_not' : quadPart (linAut e F) ∉ R4 := by
      rcases Submodule.mem_sup.mp hF with ⟨af, haf, tf, htf, rfl⟩
      rw [map_add, map_add, quadPart_eq_zero_of_mem_affSpace (heAff af haf), zero_add,
        homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 (heT4 tf htf))]
      intro hmem
      apply hF2_not
      rw [map_add, quadPart_eq_zero_of_mem_affSpace haf, zero_add,
        homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 htf)]
      simpa [he_inv] using heR4 _ hmem
    have hUc' : (linAut e u * linAut e v + linAut e a) * linAut e c' = linAut e F := by
      rw [← map_mul, ← map_add, ← map_mul, hUc]
    exact no_seed_using_first_feedback_r0 (heAffR u hu) (heAffR v hv) h4' h3' hh0'
      (heAffR a ha) (heAffR c' hc') (heAffT F hF) hF2_not' hUc'
  rcases hM_cases with hEq0 | hEq1 | hEqInf
  · exact no_seed_using_first_feedback_r0 hu hv h4 (hhigh.trans hEq0) (hEq0 ▸ hhh0)
      ha hc' hF hF2_not hUc
  · exact htransport swap01Lin
      (fun f ↦ by simpa only [← swap01Aut_eq_linAut] using swap01Aut_invol f)
      (fun f hf ↦ by simpa only [← swap01Aut_eq_linAut] using swap01Aut_mem_affSpace hf)
      (fun f hf ↦ by simpa only [← swap01Aut_eq_linAut] using swap01Aut_mem_R4 hf)
      (fun f hf ↦ by simpa only [← swap01Aut_eq_linAut] using swap01Aut_mem_T4 hf)
      r1 r1_mem_R4 (by rw [← swap01Aut_eq_linAut]; exact swap01Aut_r1)
      (hhigh.trans hEq1)
  · exact htransport swap0InfLin
      (fun f ↦ by simpa only [← swap0InfAut_eq_linAut] using swap0InfAut_invol f)
      (fun f hf ↦ by simpa only [← swap0InfAut_eq_linAut] using swap0InfAut_mem_affSpace hf)
      (fun f hf ↦ by simpa only [← swap0InfAut_eq_linAut] using swap0InfAut_mem_R4 hf)
      (fun f hf ↦ by simpa only [← swap0InfAut_eq_linAut] using swap0InfAut_mem_T4 hf)
      rInf rInf_mem_R4 (by rw [← swap0InfAut_eq_linAut]; exact swap0InfAut_rInf)
      (hhigh.trans hEqInf)

end NoSeedUsingFirstFeedback

end Papers.arxiv_2608_30238

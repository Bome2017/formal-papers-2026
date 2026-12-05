/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Caviglia, Amartya Goswami, "A
   Mayer-Vietoris calculus for regular denominators", arXiv:2608.21102,
   https://arxiv.org/abs/2608.21102. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21102.Basic

/-!
# The Mayer–Vietoris Six-Term Exact Sequence for Regular Denominators

This module formalizes Section 2 of Caviglia and Goswami, *A Mayer-Vietoris calculus for regular
denominators* (`arXiv:2608.21102`). Starting from `Papers.arxiv_2608_21102.Basic`, we construct
the explicit connecting and induced homomorphisms `mvEta`, `mvAlpha`, `mvDelta`, `mvBeta`, and
`mvGamma`, prove the six-term Mayer–Vietoris exact sequence (`mayerVietoris_exactSequence`),
describe `ker(δ_a)` via colon ideals (`ker_mvDelta_eq`, `mvDelta_injective_iff`), and establish the
colon-sum criterion (`mem_regDenomSet_inter_iff_colon_sup_eq`) and inclusion chain
(`regDenomSet_inf_inter_regDenomSet_sup_subset`, `regDenomSet_inter_subset_regDenomSet_inf`,
`regDenomSet_inter_eq_regDenomSet_inf_of_isCoprime`).

## Main declarations

* `Papers.arxiv_2608_21102.mvEta`, `mvAlpha`, `mvDelta`, `mvBeta`, `mvGamma`: the five
  homomorphisms in the Mayer–Vietoris exact sequence.
* `Papers.arxiv_2608_21102.mayerVietoris_exactSequence`: the six-term Mayer–Vietoris exact
  sequence (`thmMayerVietsequence`).
* `Papers.arxiv_2608_21102.ker_mvDelta_eq`,
  `Papers.arxiv_2608_21102.map_subtype_ker_mvDelta_eq`,
  `Papers.arxiv_2608_21102.mvDelta_injective_iff`: kernel description and injectivity criterion
  for `δ_a` (`remkerdelta`).
* `Papers.arxiv_2608_21102.mem_regDenomSet_inter_iff_colon_sup_eq`: equivalence between
  `a ∈ S_I ∩ S_J` and `(I : a) + (J : a) = I + J` for `a ∈ S_{I ⊓ J}` (`propeqfacts`).
* `Papers.arxiv_2608_21102.regDenomSet_inf_inter_regDenomSet_sup_subset`,
  `Papers.arxiv_2608_21102.regDenomSet_inter_subset_regDenomSet_inf`,
  `Papers.arxiv_2608_21102.regDenomSet_inter_eq_regDenomSet_inf_of_sup_eq_top`,
  `Papers.arxiv_2608_21102.regDenomSet_inter_eq_regDenomSet_inf_of_isCoprime`: inclusion chain
  and comaximal equality (`propchain`).

## Source correspondence

* Section 2, Theorem 2.1 (`thmMayerVietsequence`): `mvEta`, `mvAlpha`, `mvDelta`, `mvBeta`,
  `mvGamma`, `mayerVietoris_exactSequence`.
* Section 2, Remark 2.2 (`remkerdelta`): `ker_mvDelta_eq`, `map_subtype_ker_mvDelta_eq`,
  `mvDelta_injective_iff`.
* Section 2, Proposition 2.3 (`propeqfacts`): `mem_regDenomSet_inter_iff_colon_sup_eq`.
* Section 2, Proposition 2.5 (`propchain`): `regDenomSet_inf_inter_regDenomSet_sup_subset`,
  `regDenomSet_inter_subset_regDenomSet_inf`,
  `regDenomSet_inter_eq_regDenomSet_inf_of_sup_eq_top`,
  `regDenomSet_inter_eq_regDenomSet_inf_of_isCoprime`.
-/

namespace Papers.arxiv_2608_21102

section MayerVietorisSequence

variable {A : Type*} [CommRing A]

private lemma exists_mem_inf_sup_of_mem_regDenomKer_sup (I J : Ideal A) (a : A)
    (z : regDenomKer (I ⊔ J) a) :
    ∃ (c i j : A), (Submodule.Quotient.mk c : A ⧸ (I ⊔ J)) = z.1 ∧
      i ∈ I ∧ j ∈ J ∧ a * c = i + j := by
  rcases z with ⟨w, hw⟩
  induction w using Submodule.Quotient.induction_on with
  | H c =>
    rw [mk_mem_regDenomKer_iff, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm,
      Submodule.mem_sup] at hw
    rcases hw with ⟨i, hi, j, hj, hij⟩
    exact ⟨c, i, j, rfl, hi, hj, hij.symm⟩

private lemma mvDelta_wellDefined (I J : Ideal A) (a c₁ c₂ i₁ i₂ j₁ j₂ : A)
    (hc : (Submodule.Quotient.mk c₁ : A ⧸ (I ⊔ J)) = Submodule.Quotient.mk c₂)
    (hi₁ : i₁ ∈ I) (hj₁ : j₁ ∈ J) (h₁ : a * c₁ = i₁ + j₁)
    (hi₂ : i₂ ∈ I) (hj₂ : j₂ ∈ J) (h₂ : a * c₂ = i₂ + j₂) :
    (regDenomCokerEquivQuot (I ⊓ J) a).symm (Submodule.Quotient.mk j₁) =
      (regDenomCokerEquivQuot (I ⊓ J) a).symm (Submodule.Quotient.mk j₂) := by
  congr 1
  rw [Submodule.Quotient.eq]
  rw [Submodule.Quotient.eq, Submodule.mem_sup] at hc
  rcases hc with ⟨u, hu, v, hv, huv⟩
  have hdiff : j₁ - j₂ = (i₂ - i₁ + a * u) + a * v := by
    have : a * (c₁ - c₂) = a * (u + v) := congrArg (a * ·) huv.symm
    calc
      j₁ - j₂ = (a * c₁ - i₁) - (a * c₂ - i₂) := by rw [h₁, h₂]; ring
      _ = a * (c₁ - c₂) + (i₂ - i₁) := by ring
      _ = a * (u + v) + (i₂ - i₁) := by rw [this]
      _ = (i₂ - i₁ + a * u) + a * v := by ring
  have hmem_inf : i₂ - i₁ + a * u ∈ I ⊓ J := by
    refine Ideal.mem_inf.mpr ⟨I.add_mem (I.sub_mem hi₂ hi₁) (I.mul_mem_left a hu), ?_⟩
    have heq : i₂ - i₁ + a * u = j₁ - j₂ - a * v := by
      calc
        i₂ - i₁ + a * u = (i₂ - i₁ + a * u) + a * v - a * v := by ring
        _ = j₁ - j₂ - a * v := by rw [← hdiff]
    rw [heq]
    exact J.sub_mem (J.sub_mem hj₁ hj₂) (J.mul_mem_left a hv)
  rw [hdiff]
  exact Submodule.add_mem_sup hmem_inf (Ideal.mem_span_singleton.mpr ⟨v, rfl⟩)

public section

/-- The map `η_a : K_a^{I ⊓ J} →ₗ[A] K_a^I × K_a^J` sending `c + (I ⊓ J)` to `(c + I, c + J)`. -/
def mvEta (I J : Ideal A) (a : A) :
    regDenomKer (I ⊓ J) a →ₗ[A] regDenomKer I a × regDenomKer J a where
  toFun x :=
    (⟨Submodule.factor (inf_le_left : I ⊓ J ≤ I) x.1, by
      rcases x with ⟨z, hz⟩
      induction z using Submodule.Quotient.induction_on with
      | H c =>
        change (Submodule.Quotient.mk c : A ⧸ I) ∈ regDenomKer I a
        rw [mk_mem_regDenomKer_iff, Submodule.mem_colon_singleton] at hz ⊢
        exact (inf_le_left : I ⊓ J ≤ I) hz⟩,
     ⟨Submodule.factor (inf_le_right : I ⊓ J ≤ J) x.1, by
      rcases x with ⟨z, hz⟩
      induction z using Submodule.Quotient.induction_on with
      | H c =>
        change (Submodule.Quotient.mk c : A ⧸ J) ∈ regDenomKer J a
        rw [mk_mem_regDenomKer_iff, Submodule.mem_colon_singleton] at hz ⊢
        exact (inf_le_right : I ⊓ J ≤ J) hz⟩)
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

theorem mvEta_apply (I J : Ideal A) (a c : A)
    (hc : (Submodule.Quotient.mk c : A ⧸ (I ⊓ J)) ∈ regDenomKer (I ⊓ J) a) :
    mvEta I J a ⟨Submodule.Quotient.mk c, hc⟩ =
      (⟨Submodule.Quotient.mk c, by
          rw [mk_mem_regDenomKer_iff, Submodule.mem_colon_singleton] at hc ⊢
          exact (inf_le_left : I ⊓ J ≤ I) hc⟩,
       ⟨Submodule.Quotient.mk c, by
          rw [mk_mem_regDenomKer_iff, Submodule.mem_colon_singleton] at hc ⊢
          exact (inf_le_right : I ⊓ J ≤ J) hc⟩) :=
  (rfl)

/-- The map `α_a : K_a^I × K_a^J →ₗ[A] K_a^{I ⊔ J}` sending `(d + I, b + J)` to
`d - b + (I ⊔ J)`. -/
def mvAlpha (I J : Ideal A) (a : A) :
    regDenomKer I a × regDenomKer J a →ₗ[A] regDenomKer (I ⊔ J) a where
  toFun p :=
    ⟨Submodule.factor (le_sup_left : I ≤ I ⊔ J) p.1.1 -
        Submodule.factor (le_sup_right : J ≤ I ⊔ J) p.2.1, by
      rcases p with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      induction x using Submodule.Quotient.induction_on with
      | H d =>
        induction y using Submodule.Quotient.induction_on with
        | H b =>
          rw [mk_mem_regDenomKer_iff, Submodule.mem_colon_singleton] at hx hy
          change (Submodule.Quotient.mk (d - b) : A ⧸ (I ⊔ J)) ∈ regDenomKer (I ⊔ J) a
          rw [mk_mem_regDenomKer_iff, Submodule.mem_colon_singleton, smul_eq_mul, sub_mul]
          exact Submodule.sub_mem _ ((le_sup_left : I ≤ I ⊔ J) hx)
            ((le_sup_right : J ≤ I ⊔ J) hy)⟩
  map_add' p q := by
    ext
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]
    ring
  map_smul' r p := by
    ext
    simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, map_smul, RingHom.id_apply,
      smul_sub]

theorem mvAlpha_apply (I J : Ideal A) (a d b : A)
    (hd : (Submodule.Quotient.mk d : A ⧸ I) ∈ regDenomKer I a)
    (hb : (Submodule.Quotient.mk b : A ⧸ J) ∈ regDenomKer J a) :
    (mvAlpha I J a (⟨Submodule.Quotient.mk d, hd⟩, ⟨Submodule.Quotient.mk b, hb⟩) :
      A ⧸ (I ⊔ J)) = Submodule.Quotient.mk (d - b) :=
  (rfl)

/-- The connecting homomorphism `δ_a : K_a^{I ⊔ J} →ₗ[A] C_a^{I ⊓ J}` sending
`c + (I ⊔ J)` (with `a * c = i + j`, `i ∈ I`, `j ∈ J`) to `j + (I ⊓ J + aA)`. -/
noncomputable def mvDelta (I J : Ideal A) (a : A) :
    regDenomKer (I ⊔ J) a →ₗ[A] regDenomCoker (I ⊓ J) a where
  toFun z :=
    let h := exists_mem_inf_sup_of_mem_regDenomKer_sup I J a z
    (regDenomCokerEquivQuot (I ⊓ J) a).symm
      (Submodule.Quotient.mk h.choose_spec.choose_spec.choose)
  map_add' z₁ z₂ := by
    dsimp only
    let h₁ := exists_mem_inf_sup_of_mem_regDenomKer_sup I J a z₁
    let h₂ := exists_mem_inf_sup_of_mem_regDenomKer_sup I J a z₂
    let h₁₂ := exists_mem_inf_sup_of_mem_regDenomKer_sup I J a (z₁ + z₂)
    obtain ⟨hc₁, hi₁, hj₁, heq₁⟩ := h₁.choose_spec.choose_spec.choose_spec
    obtain ⟨hc₂, hi₂, hj₂, heq₂⟩ := h₂.choose_spec.choose_spec.choose_spec
    obtain ⟨hc₁₂, hi₁₂, hj₁₂, heq₁₂⟩ := h₁₂.choose_spec.choose_spec.choose_spec
    rw [← map_add, ← Submodule.Quotient.mk_add]
    refine mvDelta_wellDefined I J a _ (h₁.choose + h₂.choose) _ _ _ _ ?_ hi₁₂ hj₁₂ heq₁₂
      (I.add_mem hi₁ hi₂) (J.add_mem hj₁ hj₂) ?_
    · rw [Submodule.Quotient.mk_add, hc₁, hc₂, hc₁₂, Submodule.coe_add]
    · have hadd : a * h₁.choose + a * h₂.choose =
          (h₁.choose_spec.choose + h₁.choose_spec.choose_spec.choose) +
            (h₂.choose_spec.choose + h₂.choose_spec.choose_spec.choose) :=
        congrArg₂ (· + ·) heq₁ heq₂
      calc
        a * (h₁.choose + h₂.choose) = a * h₁.choose + a * h₂.choose := mul_add _ _ _
        _ = (h₁.choose_spec.choose + h₁.choose_spec.choose_spec.choose) +
              (h₂.choose_spec.choose + h₂.choose_spec.choose_spec.choose) := hadd
        _ = (h₁.choose_spec.choose + h₂.choose_spec.choose) +
              (h₁.choose_spec.choose_spec.choose + h₂.choose_spec.choose_spec.choose) := by ring
  map_smul' r z := by
    dsimp only [RingHom.id_apply]
    let h := exists_mem_inf_sup_of_mem_regDenomKer_sup I J a z
    let hr := exists_mem_inf_sup_of_mem_regDenomKer_sup I J a (r • z)
    obtain ⟨hc, hi, hj, heq⟩ := h.choose_spec.choose_spec.choose_spec
    obtain ⟨hcr, hir, hjr, heqr⟩ := hr.choose_spec.choose_spec.choose_spec
    rw [← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul]
    refine mvDelta_wellDefined I J a _ (r * h.choose) _ _ _ _ ?_ hir hjr heqr
      (I.mul_mem_left r hi) (J.mul_mem_left r hj) ?_
    · calc
        (Submodule.Quotient.mk hr.choose : A ⧸ (I ⊔ J)) = ↑(r • z) := hcr
        _ = r • (z : A ⧸ (I ⊔ J)) := rfl
        _ = r • Submodule.Quotient.mk h.choose := congrArg (r • ·) hc.symm
        _ = Submodule.Quotient.mk (r * h.choose) := by
          rw [← Submodule.Quotient.mk_smul, smul_eq_mul]
    · have hmul : r * (a * h.choose) =
          r * (h.choose_spec.choose + h.choose_spec.choose_spec.choose) :=
        congrArg (r * ·) heq
      calc
        a * (r * h.choose) = r * (a * h.choose) := by ring
        _ = r * (h.choose_spec.choose + h.choose_spec.choose_spec.choose) := hmul
        _ = r * h.choose_spec.choose + r * h.choose_spec.choose_spec.choose := mul_add _ _ _

theorem mvDelta_apply (I J : Ideal A) (a c i j : A)
    (hc : (Submodule.Quotient.mk c : A ⧸ (I ⊔ J)) ∈ regDenomKer (I ⊔ J) a)
    (hi : i ∈ I) (hj : j ∈ J) (h : a * c = i + j) :
    mvDelta I J a ⟨Submodule.Quotient.mk c, hc⟩ =
      (regDenomCokerEquivQuot (I ⊓ J) a).symm (Submodule.Quotient.mk j) := by
  change (regDenomCokerEquivQuot (I ⊓ J) a).symm _ = _
  let h₀ := exists_mem_inf_sup_of_mem_regDenomKer_sup I J a ⟨Submodule.Quotient.mk c, hc⟩
  obtain ⟨hc₀, hi₀, hj₀, heq₀⟩ := h₀.choose_spec.choose_spec.choose_spec
  exact mvDelta_wellDefined I J a _ c _ i _ j hc₀ hi₀ hj₀ heq₀ hi hj h

/-- The map `β_a : C_a^{I ⊓ J} →ₗ[A] C_a^I × C_a^J` induced by canonical projections. -/
def mvBeta (I J : Ideal A) (a : A) :
    regDenomCoker (I ⊓ J) a →ₗ[A] regDenomCoker I a × regDenomCoker J a :=
  ((regDenomCokerEquivQuot I a).symm.toLinearMap.comp
      (Submodule.factor (sup_le_sup_right inf_le_left _)) |>.prod
    ((regDenomCokerEquivQuot J a).symm.toLinearMap.comp
      (Submodule.factor (sup_le_sup_right inf_le_right _)))).comp
    (regDenomCokerEquivQuot (I ⊓ J) a).toLinearMap

theorem mvBeta_apply (I J : Ideal A) (a d : A) :
    mvBeta I J a ((regDenomCokerEquivQuot (I ⊓ J) a).symm (Submodule.Quotient.mk d)) =
      ((regDenomCokerEquivQuot I a).symm (Submodule.Quotient.mk d),
       (regDenomCokerEquivQuot J a).symm (Submodule.Quotient.mk d)) := by
  dsimp [mvBeta]
  simp only [LinearMap.prod_apply, LinearEquiv.apply_symm_apply]
  ext <;> rfl

/-- The map `γ_a : C_a^I × C_a^J →ₗ[A] C_a^{I ⊔ J}` sending `(d + (I + aA), b + (J + aA))` to
`d - b + (I + J + aA)`. -/
def mvGamma (I J : Ideal A) (a : A) :
    regDenomCoker I a × regDenomCoker J a →ₗ[A] regDenomCoker (I ⊔ J) a :=
  (regDenomCokerEquivQuot (I ⊔ J) a).symm.toLinearMap.comp
    ((Submodule.factor (sup_le_sup_right le_sup_left _)).comp
        (regDenomCokerEquivQuot I a).toLinearMap ∘ₗ LinearMap.fst A _ _ -
      (Submodule.factor (sup_le_sup_right le_sup_right _)).comp
        (regDenomCokerEquivQuot J a).toLinearMap ∘ₗ LinearMap.snd A _ _)

theorem mvGamma_apply (I J : Ideal A) (a d b : A) :
    mvGamma I J a ((regDenomCokerEquivQuot I a).symm (Submodule.Quotient.mk d),
      (regDenomCokerEquivQuot J a).symm (Submodule.Quotient.mk b)) =
      (regDenomCokerEquivQuot (I ⊔ J) a).symm (Submodule.Quotient.mk (d - b)) := by
  dsimp [mvGamma]
  simp only [LinearEquiv.apply_symm_apply]
  congr 1

/-- Exactness at `K_a^{I ⊓ J}`: `η_a` is injective. -/
theorem mvEta_injective (I J : Ideal A) (a : A) : Function.Injective (mvEta I J a) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨x, hx⟩ h
  induction x using Submodule.Quotient.induction_on with
  | H c =>
    have h1 : (Submodule.Quotient.mk c : A ⧸ I) = 0 := congrArg (fun p ↦ p.1.1) h
    have h2 : (Submodule.Quotient.mk c : A ⧸ J) = 0 := congrArg (fun p ↦ p.2.1) h
    rw [Submodule.Quotient.mk_eq_zero] at h1 h2
    ext
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_inf.mpr ⟨h1, h2⟩)

/-- Exactness at `K_a^I × K_a^J`: `im(η_a) = ker(α_a)`. -/
theorem range_mvEta_eq_ker_mvAlpha (I J : Ideal A) (a : A) :
    LinearMap.range (mvEta I J a) = LinearMap.ker (mvAlpha I J a) := by
  ext ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  induction x using Submodule.Quotient.induction_on with
  | H d =>
    induction y using Submodule.Quotient.induction_on with
    | H b =>
      rw [LinearMap.mem_range, LinearMap.mem_ker, Subtype.ext_iff, mvAlpha_apply,
        ZeroMemClass.coe_zero, Submodule.Quotient.mk_eq_zero, Submodule.mem_sup]
      constructor
      · rintro ⟨⟨z, hz⟩, h⟩
        induction z using Submodule.Quotient.induction_on with
        | H c =>
          have h1 : (Submodule.Quotient.mk c : A ⧸ I) = Submodule.Quotient.mk d :=
            congrArg (fun p ↦ p.1.1) h
          have h2 : (Submodule.Quotient.mk c : A ⧸ J) = Submodule.Quotient.mk b :=
            congrArg (fun p ↦ p.2.1) h
          rw [Submodule.Quotient.eq] at h1 h2
          refine ⟨d - c, I.neg_mem_iff.mp (by simpa using h1), c - b, h2, by ring⟩
      · rintro ⟨u, hu, v, hv, huv⟩
        have hc_eq : d - u = b + v := by
          calc
            d - u = (d - b) + b - u := by ring
            _ = (u + v) + b - u := by rw [← huv]
            _ = b + v := by ring
        have hdI : d * a ∈ I :=
          Submodule.mem_colon_singleton.mp ((mk_mem_regDenomKer_iff I a d).mp hx)
        have hbJ : b * a ∈ J :=
          Submodule.mem_colon_singleton.mp ((mk_mem_regDenomKer_iff J a b).mp hy)
        have hc_ker : (Submodule.Quotient.mk (d - u) : A ⧸ (I ⊓ J)) ∈ regDenomKer (I ⊓ J) a := by
          rw [mk_mem_regDenomKer_iff, Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_inf]
          refine ⟨by rw [sub_mul]; exact I.sub_mem hdI (I.mul_mem_right a hu), ?_⟩
          rw [hc_eq, add_mul]
          exact J.add_mem hbJ (J.mul_mem_right a hv)
        refine ⟨⟨Submodule.Quotient.mk (d - u), hc_ker⟩, ?_⟩
        ext <;> simp only [mvEta_apply, Submodule.Quotient.eq]
        · exact I.neg_mem_iff.mp (by simpa using hu)
        · rw [hc_eq]
          simpa using hv

/-- Exactness at `K_a^{I ⊔ J}`: `im(α_a) = ker(δ_a)`. -/
theorem range_mvAlpha_eq_ker_mvDelta (I J : Ideal A) (a : A) :
    LinearMap.range (mvAlpha I J a) = LinearMap.ker (mvDelta I J a) := by
  ext ⟨z, hz⟩
  induction z using Submodule.Quotient.induction_on with
  | H c =>
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    have hz' := hz
    rw [mk_mem_regDenomKer_iff, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm,
      Submodule.mem_sup] at hz'
    rcases hz' with ⟨i, hi, j, hj, hij⟩
    rw [mvDelta_apply I J a c i j hz hi hj hij.symm, map_eq_zero_iff _ (EquivLike.injective _),
      Submodule.Quotient.mk_eq_zero, Submodule.mem_sup]
    constructor
    · rintro ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, h⟩
      induction x using Submodule.Quotient.induction_on with
      | H d =>
        induction y using Submodule.Quotient.induction_on with
        | H b =>
          have hdb : (Submodule.Quotient.mk (d - b) : A ⧸ (I ⊔ J)) = Submodule.Quotient.mk c :=
            congrArg Subtype.val h
          rw [Submodule.Quotient.eq, Submodule.mem_sup] at hdb
          rcases hdb with ⟨u, hu, v, hv, huv⟩
          have hdI : d * a ∈ I :=
            Submodule.mem_colon_singleton.mp ((mk_mem_regDenomKer_iff I a d).mp hx)
          have hbJ' : b ∈ J.colon {a} := (mk_mem_regDenomKer_iff J a b).mp hy
          have hbv : -b - v ∈ J.colon {a} :=
            (J.colon {a}).sub_mem ((J.colon {a}).neg_mem hbJ')
              (Submodule.mem_colon_singleton.mpr (J.mul_mem_right a hv))
          have hbv' : a * (-b - v) ∈ J := by
            simpa [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] using hbv
          have hw : j - a * (-b - v) ∈ I ⊓ J := by
            rw [Ideal.mem_inf]
            refine ⟨?_, J.sub_mem hj hbv'⟩
            have heq : j - a * (-b - v) = d * a - i - a * u := by
              have : a * (u + v) = a * (d - b - c) := congrArg (a * ·) huv
              calc
                j - a * (-b - v) = (a * c - i) + a * b + a * v := by rw [← hij]; ring
                _ = d * a - i - a * (d - b - c) + a * v := by ring
                _ = d * a - i - a * (u + v) + a * v := by rw [← this]
                _ = d * a - i - a * u := by ring
            rw [heq]
            exact I.sub_mem (I.sub_mem hdI hi) (I.mul_mem_left a hu)
          refine ⟨j - a * (-b - v), hw, a * (-b - v),
            Ideal.mem_span_singleton.mpr ⟨-b - v, rfl⟩, by ring⟩
    · rintro ⟨w, hw, s, hs, hjws⟩
      rw [Ideal.mem_span_singleton] at hs
      rcases hs with ⟨r, rfl⟩
      have hwI : w ∈ I := (Ideal.mem_inf.mp hw).1
      have hwJ : w ∈ J := (Ideal.mem_inf.mp hw).2
      have hdI : a * (c - r) ∈ I := by
        have : a * (c - r) = i + w := by
          calc
            a * (c - r) = a * c - a * r := mul_sub _ _ _
            _ = i + j - a * r := by rw [← hij]
            _ = i + (w + a * r) - a * r := by rw [hjws]
            _ = i + w := by ring
        rw [this]
        exact I.add_mem hi hwI
      have hbJ : a * (-r) ∈ J := by
        have : a * (-r) = w - j := by
          calc
            a * (-r) = -(a * r) := mul_neg _ _
            _ = w - (w + a * r) := by ring
            _ = w - j := by rw [← hjws]
        rw [this]
        exact J.sub_mem hwJ hj
      refine ⟨(⟨Submodule.Quotient.mk (c - r),
          (mk_mem_regDenomKer_iff I a (c - r)).mpr
            (Submodule.mem_colon_singleton.mpr (by simpa [smul_eq_mul, mul_comm] using hdI))⟩,
        ⟨Submodule.Quotient.mk (-r),
          (mk_mem_regDenomKer_iff J a (-r)).mpr
            (Submodule.mem_colon_singleton.mpr (by simpa [smul_eq_mul, mul_comm] using hbJ))⟩), ?_⟩
      ext
      simp only [mvAlpha_apply, sub_neg_eq_add, sub_add_cancel]

/-- Exactness at `C_a^{I ⊓ J}`: `im(δ_a) = ker(β_a)`. -/
theorem range_mvDelta_eq_ker_mvBeta (I J : Ideal A) (a : A) :
    LinearMap.range (mvDelta I J a) = LinearMap.ker (mvBeta I J a) := by
  ext y
  obtain ⟨y', rfl⟩ := (regDenomCokerEquivQuot (I ⊓ J) a).symm.surjective y
  induction y' using Submodule.Quotient.induction_on with
  | H d =>
    rw [LinearMap.mem_range, LinearMap.mem_ker, mvBeta_apply, Prod.mk_eq_zero,
      map_eq_zero_iff _ (EquivLike.injective _), map_eq_zero_iff _ (EquivLike.injective _),
      Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero, Submodule.mem_sup,
      Submodule.mem_sup]
    constructor
    · rintro ⟨⟨z, hz⟩, h⟩
      induction z using Submodule.Quotient.induction_on with
      | H c =>
        have hz' := hz
        rw [mk_mem_regDenomKer_iff, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm,
          Submodule.mem_sup] at hz'
        rcases hz' with ⟨i, hi, j, hj, hij⟩
        rw [mvDelta_apply I J a c i j hz hi hj hij.symm,
          (regDenomCokerEquivQuot (I ⊓ J) a).symm.injective.eq_iff, Submodule.Quotient.eq,
          Submodule.mem_sup] at h
        rcases h with ⟨w, hw, s, hs, hjds⟩
        rw [Ideal.mem_span_singleton] at hs
        rcases hs with ⟨r, rfl⟩
        have hwI : w ∈ I := (Ideal.mem_inf.mp hw).1
        have hwJ : w ∈ J := (Ideal.mem_inf.mp hw).2
        have hd_eq : d = j - w - a * r := by
          calc
            d = j - (j - d) := by ring
            _ = j - (w + a * r) := by rw [hjds]
            _ = j - w - a * r := by ring
        refine ⟨⟨-i - w, I.sub_mem (I.neg_mem hi) hwI,
            a * (c - r), Ideal.mem_span_singleton.mpr ⟨c - r, rfl⟩, ?_⟩,
          ⟨j - w, J.sub_mem hj hwJ,
            a * (-r), Ideal.mem_span_singleton.mpr ⟨-r, rfl⟩, ?_⟩⟩
        · calc
            -i - w + a * (c - r) = (a * c - i) - w - a * r := by ring
            _ = j - w - a * r := by rw [← hij]; ring
            _ = d := hd_eq.symm
        · calc
            j - w + a * (-r) = j - w - a * r := by ring
            _ = d := hd_eq.symm
    · rintro ⟨⟨i₁, hi₁, s₁, hs₁, hd₁⟩, ⟨j₁, hj₁, s₂, hs₂, hd₂⟩⟩
      rw [Ideal.mem_span_singleton] at hs₁ hs₂
      rcases hs₁ with ⟨c₁, rfl⟩
      rcases hs₂ with ⟨c₂, rfl⟩
      have hac : a * (c₁ - c₂) = (-i₁) + j₁ := by
        calc
          a * (c₁ - c₂) = (i₁ + a * c₁) - i₁ - (j₁ + a * c₂) + j₁ := by ring
          _ = d - i₁ - d + j₁ := by rw [hd₁, hd₂]
          _ = (-i₁) + j₁ := by ring
      have hc_ker : (Submodule.Quotient.mk (c₁ - c₂) : A ⧸ (I ⊔ J)) ∈
          regDenomKer (I ⊔ J) a := by
        rw [mk_mem_regDenomKer_iff, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm, hac]
        exact Submodule.add_mem_sup (I.neg_mem hi₁) hj₁
      refine ⟨⟨Submodule.Quotient.mk (c₁ - c₂), hc_ker⟩, ?_⟩
      rw [mvDelta_apply I J a (c₁ - c₂) (-i₁) j₁ hc_ker (I.neg_mem hi₁) hj₁ hac]
      congr 1
      rw [Submodule.Quotient.eq, Submodule.mem_sup]
      refine ⟨0, Ideal.zero_mem _, a * (-c₂), Ideal.mem_span_singleton.mpr ⟨-c₂, rfl⟩, ?_⟩
      calc
        0 + a * (-c₂) = j₁ - (j₁ + a * c₂) := by ring
        _ = j₁ - d := by rw [hd₂]

/-- Exactness at `C_a^I × C_a^J`: `im(β_a) = ker(γ_a)`. -/
theorem range_mvBeta_eq_ker_mvGamma (I J : Ideal A) (a : A) :
    LinearMap.range (mvBeta I J a) = LinearMap.ker (mvGamma I J a) := by
  ext ⟨y₁, y₂⟩
  obtain ⟨z₁, rfl⟩ := (regDenomCokerEquivQuot I a).symm.surjective y₁
  obtain ⟨z₂, rfl⟩ := (regDenomCokerEquivQuot J a).symm.surjective y₂
  induction z₁ using Submodule.Quotient.induction_on with
  | H d =>
    induction z₂ using Submodule.Quotient.induction_on with
    | H b =>
      rw [LinearMap.mem_range, LinearMap.mem_ker, mvGamma_apply,
        map_eq_zero_iff _ (EquivLike.injective _), Submodule.Quotient.mk_eq_zero,
        Submodule.mem_sup]
      constructor
      · rintro ⟨y, h⟩
        obtain ⟨z, rfl⟩ := (regDenomCokerEquivQuot (I ⊓ J) a).symm.surjective y
        induction z using Submodule.Quotient.induction_on with
        | H x =>
          rw [mvBeta_apply, Prod.mk.injEq,
            (regDenomCokerEquivQuot I a).symm.injective.eq_iff,
            (regDenomCokerEquivQuot J a).symm.injective.eq_iff,
            Submodule.Quotient.eq, Submodule.Quotient.eq, Submodule.mem_sup, Submodule.mem_sup] at h
          rcases h with ⟨⟨i, hi, s₁, hs₁, hxd⟩, ⟨j, hj, s₂, hs₂, hxb⟩⟩
          refine ⟨-i + j, Submodule.add_mem_sup (I.neg_mem hi) hj, s₂ - s₁,
            Submodule.sub_mem _ hs₂ hs₁, ?_⟩
          calc
            (-i + j) + (s₂ - s₁) = (x - b) - (x - d) := by rw [← hxd, ← hxb]; ring
            _ = d - b := by ring
      · rintro ⟨w, hw, s, hs, hwdb⟩
        rw [Submodule.mem_sup] at hw
        rcases hw with ⟨u, hu, v, hv, rfl⟩
        rw [Ideal.mem_span_singleton] at hs
        rcases hs with ⟨r, rfl⟩
        refine ⟨(regDenomCokerEquivQuot (I ⊓ J) a).symm (Submodule.Quotient.mk (d - u)), ?_⟩
        rw [mvBeta_apply, Prod.mk.injEq,
          (regDenomCokerEquivQuot I a).symm.injective.eq_iff,
          (regDenomCokerEquivQuot J a).symm.injective.eq_iff,
          Submodule.Quotient.eq, Submodule.Quotient.eq, Submodule.mem_sup, Submodule.mem_sup]
        refine ⟨⟨-u, I.neg_mem hu, 0, Ideal.zero_mem _, by ring⟩,
          ⟨v, hv, a * r, Ideal.mem_span_singleton.mpr ⟨r, rfl⟩, ?_⟩⟩
        calc
          v + a * r = (u + v) + a * r - u := by ring
          _ = (d - b) - u := by rw [hwdb]
          _ = d - u - b := by ring

/-- Exactness at `C_a^{I ⊔ J}`: `γ_a` is surjective. -/
theorem mvGamma_surjective (I J : Ideal A) (a : A) : Function.Surjective (mvGamma I J a) := by
  intro y
  obtain ⟨z, rfl⟩ := (regDenomCokerEquivQuot (I ⊔ J) a).symm.surjective y
  induction z using Submodule.Quotient.induction_on with
  | H d =>
    refine ⟨((regDenomCokerEquivQuot I a).symm (Submodule.Quotient.mk d),
      (regDenomCokerEquivQuot J a).symm (Submodule.Quotient.mk 0)), ?_⟩
    rw [mvGamma_apply, sub_zero]

/-- The six-term Mayer–Vietoris exact sequence for regular denominators:
`0 → K_a^{I ⊓ J} → K_a^I × K_a^J → K_a^{I ⊔ J} → C_a^{I ⊓ J} → C_a^I × C_a^J → C_a^{I ⊔ J} → 0`. -/
theorem mayerVietoris_exactSequence (I J : Ideal A) (a : A) :
    Function.Injective (mvEta I J a) ∧
    Function.Exact (mvEta I J a) (mvAlpha I J a) ∧
    Function.Exact (mvAlpha I J a) (mvDelta I J a) ∧
    Function.Exact (mvDelta I J a) (mvBeta I J a) ∧
    Function.Exact (mvBeta I J a) (mvGamma I J a) ∧
    Function.Surjective (mvGamma I J a) :=
  ⟨mvEta_injective I J a,
   LinearMap.exact_iff.mpr (range_mvEta_eq_ker_mvAlpha I J a).symm,
   LinearMap.exact_iff.mpr (range_mvAlpha_eq_ker_mvDelta I J a).symm,
   LinearMap.exact_iff.mpr (range_mvDelta_eq_ker_mvBeta I J a).symm,
   LinearMap.exact_iff.mpr (range_mvBeta_eq_ker_mvGamma I J a).symm,
   mvGamma_surjective I J a⟩

/-- Inside `K_a^{I ⊔ J}`, `ker(δ_a)` consists precisely of the classes represented by elements of
`(I : a) + (J : a)`. -/
theorem ker_mvDelta_eq (I J : Ideal A) (a : A) :
    LinearMap.ker (mvDelta I J a) =
      Submodule.comap (regDenomKer (I ⊔ J) a).subtype
        (Submodule.map (Submodule.mkQ (I ⊔ J)) (I.colon {a} ⊔ J.colon {a})) := by
  rw [← range_mvAlpha_eq_ker_mvDelta]
  ext ⟨z, hz⟩
  induction z using Submodule.Quotient.induction_on with
  | H c =>
    rw [LinearMap.mem_range, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_map]
    constructor
    · rintro ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, h⟩
      induction x using Submodule.Quotient.induction_on with
      | H d =>
        induction y using Submodule.Quotient.induction_on with
        | H b =>
          have hd : d ∈ I.colon {a} := (mk_mem_regDenomKer_iff I a d).mp hx
          have hb : b ∈ J.colon {a} := (mk_mem_regDenomKer_iff J a b).mp hy
          refine ⟨d - b, Submodule.sub_mem _ (Ideal.mem_sup_left hd) (Ideal.mem_sup_right hb), ?_⟩
          exact congrArg Subtype.val h
    · rintro ⟨w, hw, hwc⟩
      rw [Submodule.mem_sup] at hw
      rcases hw with ⟨d, hd, b, hb, rfl⟩
      refine ⟨(⟨Submodule.Quotient.mk d, (mk_mem_regDenomKer_iff I a d).mpr hd⟩,
        ⟨Submodule.Quotient.mk (-b), (mk_mem_regDenomKer_iff J a (-b)).mpr
          ((J.colon {a}).neg_mem hb)⟩), ?_⟩
      ext
      change (mvAlpha I J a (⟨Submodule.Quotient.mk d, _⟩,
        ⟨Submodule.Quotient.mk (-b), _⟩) : A ⧸ (I ⊔ J)) = Submodule.Quotient.mk c
      rw [mvAlpha_apply, sub_neg_eq_add]
      simpa [Submodule.mkQ_apply, Submodule.Quotient.mk_add] using hwc

/-- Viewed as a submodule of `A ⧸ (I ⊔ J)`, `ker(δ_a)` equals `((I : a) + (J : a)) / (I + J)`. -/
theorem map_subtype_ker_mvDelta_eq (I J : Ideal A) (a : A) :
    Submodule.map (regDenomKer (I ⊔ J) a).subtype (LinearMap.ker (mvDelta I J a)) =
      Submodule.map (Submodule.mkQ (I ⊔ J)) (I.colon {a} ⊔ J.colon {a}) := by
  rw [ker_mvDelta_eq]
  ext z
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨⟨w, _⟩, hw, rfl⟩
    exact Submodule.mem_comap.mp hw
  · intro hz
    rcases Submodule.mem_map.mp hz with ⟨x, hx, rfl⟩
    have hxc : x ∈ (I ⊔ J).colon {a} := by
      rw [Submodule.mem_sup] at hx
      rcases hx with ⟨u, hu, v, hv, rfl⟩
      rw [Submodule.mem_colon_singleton, smul_eq_mul, add_mul]
      rw [Submodule.mem_colon_singleton, smul_eq_mul] at hu hv
      exact Submodule.add_mem_sup hu hv
    exact ⟨⟨Submodule.mkQ (I ⊔ J) x, (mk_mem_regDenomKer_iff (I ⊔ J) a x).mpr hxc⟩,
      Submodule.mem_comap.mpr hz, rfl⟩

/-- The connecting homomorphism `δ_a` is injective if and only if `(I : a) + (J : a) = I + J`. -/
theorem mvDelta_injective_iff (I J : Ideal A) (a : A) :
    Function.Injective (mvDelta I J a) ↔ I.colon {a} ⊔ J.colon {a} = I ⊔ J := by
  rw [← LinearMap.ker_eq_bot, ker_mvDelta_eq, Submodule.eq_bot_iff]
  have hle : I ⊔ J ≤ I.colon {a} ⊔ J.colon {a} :=
    sup_le_sup (fun x hx ↦ Submodule.mem_colon_singleton.mpr (I.mul_mem_right a hx))
      (fun x hx ↦ Submodule.mem_colon_singleton.mpr (J.mul_mem_right a hx))
  constructor
  · intro h
    refine le_antisymm (fun x hx ↦ ?_) hle
    have hxc : x ∈ (I ⊔ J).colon {a} := by
      rw [Submodule.mem_sup] at hx
      rcases hx with ⟨u, hu, v, hv, rfl⟩
      rw [Submodule.mem_colon_singleton, smul_eq_mul, add_mul]
      rw [Submodule.mem_colon_singleton, smul_eq_mul] at hu hv
      exact Submodule.add_mem_sup hu hv
    have hmem : (⟨Submodule.Quotient.mk x, (mk_mem_regDenomKer_iff (I ⊔ J) a x).mpr hxc⟩ :
        regDenomKer (I ⊔ J) a) ∈
        Submodule.comap (regDenomKer (I ⊔ J) a).subtype
          (Submodule.map (Submodule.mkQ (I ⊔ J)) (I.colon {a} ⊔ J.colon {a})) := by
      rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_map]
      exact ⟨x, hx, rfl⟩
    have h0 := h _ hmem
    exact (Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val h0)
  · intro heq z hz
    rw [Submodule.mem_comap, heq, Submodule.mem_map] at hz
    rcases hz with ⟨w, hw, hzw⟩
    ext
    have hzw' : (z : A ⧸ (I ⊔ J)) = Submodule.Quotient.mk w := hzw.symm
    rw [hzw', ZeroMemClass.coe_zero, Submodule.Quotient.mk_eq_zero]
    exact hw

/-- For `a ∈ S_{I ⊓ J}`, `a ∈ S_I ∩ S_J` holds if and only if `(I : a) + (J : a) = I + J`. -/
theorem mem_regDenomSet_inter_iff_colon_sup_eq (I J : Ideal A) {a : A}
    (ha : a ∈ regDenomSet (I ⊓ J)) :
    a ∈ (regDenomSet I : Set A) ∩ regDenomSet J ↔ I.colon {a} ⊔ J.colon {a} = I ⊔ J := by
  rw [← mvDelta_injective_iff, ← LinearMap.ker_eq_bot, ← range_mvAlpha_eq_ker_mvDelta,
    LinearMap.range_eq_bot, Set.mem_inter_iff, SetLike.mem_coe, SetLike.mem_coe,
    mem_regDenomSet_iff_ker_eq_bot, mem_regDenomSet_iff_ker_eq_bot]
  have hker0 : regDenomKer (I ⊓ J) a = ⊥ := (mem_regDenomSet_iff_ker_eq_bot (I ⊓ J) a).mp ha
  have hinj : Function.Injective (mvAlpha I J a) := by
    rw [← LinearMap.ker_eq_bot, ← range_mvEta_eq_ker_mvAlpha, LinearMap.range_eq_bot]
    refine LinearMap.ext fun ⟨x, hx⟩ ↦ ?_
    rw [hker0, Submodule.mem_bot] at hx
    have hx0 : (⟨x, (by rw [hx]; exact zero_mem _ : x ∈ regDenomKer (I ⊓ J) a)⟩ :
        regDenomKer (I ⊓ J) a) = 0 := Subtype.ext hx
    rw [hx0, map_zero]
    rfl
  constructor
  · rintro ⟨hI, hJ⟩
    refine LinearMap.ext fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ ?_
    rw [hI, Submodule.mem_bot] at hx
    rw [hJ, Submodule.mem_bot] at hy
    have h0 : (⟨⟨x, (by rw [hx]; exact zero_mem _)⟩,
        ⟨y, (by rw [hy]; exact zero_mem _)⟩⟩ : regDenomKer I a × regDenomKer J a) = 0 := by
      ext <;> simp [hx, hy]
    change mvAlpha I J a _ = 0
    rw [h0, map_zero]
  · intro hα
    refine ⟨(Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_, (Submodule.eq_bot_iff _).mpr fun y hy ↦ ?_⟩
    · have h0 := hinj (by
        have h1 : mvAlpha I J a (⟨x, hx⟩, 0) = 0 := by
          rw [hα]
          rfl
        exact h1.trans (map_zero _).symm)
      exact congrArg (fun p ↦ p.1.1) h0
    · have h0 := hinj (by
        have h1 : mvAlpha I J a (0, ⟨y, hy⟩) = 0 := by
          rw [hα]
          rfl
        exact h1.trans (map_zero _).symm)
      exact congrArg (fun p ↦ p.2.1) h0

/-- Elements regular modulo both `I ⊓ J` and `I ⊔ J` are regular modulo both `I` and `J`:
`S_{I ⊓ J} ∩ S_{I ⊔ J} ⊆ S_I ∩ S_J`. -/
theorem regDenomSet_inf_inter_regDenomSet_sup_subset (I J : Ideal A) :
    (regDenomSet (I ⊓ J) : Set A) ∩ regDenomSet (I ⊔ J) ⊆
      (regDenomSet I : Set A) ∩ regDenomSet J := by
  rintro a ⟨hinf, hsup⟩
  rw [mem_regDenomSet_inter_iff_colon_sup_eq I J hinf]
  have hcol : (I ⊔ J).colon {a} = I ⊔ J := (mem_regDenomSet_iff_colon_eq (I ⊔ J) a).mp hsup
  refine le_antisymm (le_trans (sup_le ?_ ?_) hcol.le) ?_
  · exact fun x hx ↦ Submodule.mem_colon_singleton.mpr
      ((le_sup_left : I ≤ I ⊔ J) (Submodule.mem_colon_singleton.mp hx))
  · exact fun x hx ↦ Submodule.mem_colon_singleton.mpr
      ((le_sup_right : J ≤ I ⊔ J) (Submodule.mem_colon_singleton.mp hx))
  · exact sup_le_sup (fun x hx ↦ Submodule.mem_colon_singleton.mpr (I.mul_mem_right a hx))
      (fun x hx ↦ Submodule.mem_colon_singleton.mpr (J.mul_mem_right a hx))

/-- Common regular denominators of `I` and `J` are regular denominators of `I ⊓ J`:
`S_I ∩ S_J ⊆ S_{I ⊓ J}`. -/
theorem regDenomSet_inter_subset_regDenomSet_inf (I J : Ideal A) :
    (regDenomSet I : Set A) ∩ regDenomSet J ⊆ (regDenomSet (I ⊓ J) : Set A) := by
  rintro a ⟨hI, hJ⟩
  rw [SetLike.mem_coe, mem_regDenomSet_iff_ker_eq_bot] at hI hJ ⊢
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hη : mvEta I J a ⟨x, hx⟩ = 0 := by
    rcases mvEta I J a ⟨x, hx⟩ with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    have hu0 : u = 0 := by rwa [hI, Submodule.mem_bot] at hu
    have hv0 : v = 0 := by rwa [hJ, Submodule.mem_bot] at hv
    ext <;> simp [hu0, hv0]
  have hx0 : (⟨x, hx⟩ : regDenomKer (I ⊓ J) a) = 0 :=
    mvEta_injective I J a (hη.trans (map_zero _).symm)
  exact congrArg Subtype.val hx0

/-- When `I ⊔ J = ⊤` (`I + J = A`), the common regular denominators of `I` and `J` coincide with
the regular denominators of `I ⊓ J`: `S_I ∩ S_J = S_{I ⊓ J}`. -/
theorem regDenomSet_inter_eq_regDenomSet_inf_of_sup_eq_top {I J : Ideal A} (h : I ⊔ J = ⊤) :
    (regDenomSet I : Set A) ∩ regDenomSet J = (regDenomSet (I ⊓ J) : Set A) := by
  refine le_antisymm (regDenomSet_inter_subset_regDenomSet_inf I J) ?_
  have hsup : regDenomSet (I ⊔ J) = ⊤ := by
    rw [h, regDenomSet_top]
  intro a ha
  exact regDenomSet_inf_inter_regDenomSet_sup_subset I J ⟨ha, by simp [hsup]⟩

/-- When `I` and `J` are comaximal (`IsCoprime I J`), `S_I ∩ S_J = S_{I ⊓ J}`. -/
theorem regDenomSet_inter_eq_regDenomSet_inf_of_isCoprime {I J : Ideal A} (h : IsCoprime I J) :
    (regDenomSet I : Set A) ∩ regDenomSet J = (regDenomSet (I ⊓ J) : Set A) :=
  regDenomSet_inter_eq_regDenomSet_inf_of_sup_eq_top h.sup_eq

end

end MayerVietorisSequence

end Papers.arxiv_2608_21102

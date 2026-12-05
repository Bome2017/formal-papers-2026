module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht F. Verbeken, "Cyclic-by-abelian
   counterexamples to the second and third Zassenhaus conjectures", arXiv:2608.03254v1,
   https://arxiv.org/abs/2608.03254v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03254.MuUnit

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Sylow

/-!
# Group-Theoretic Obstruction for Verbeken's Counterexamples

This module formalizes Section 3.2 of Brecht F. Verbeken's paper (`arXiv:2608.03254v1`), building
on `Papers.«arxiv-2608.03254».MuUnit` (`wGen_zpow_mul_bGen`) and the quotient tower in
`Papers.«arxiv-2608.03254».QuotientTower`:
1. The semidirect-product conjugacy criterion (`semidirect_conjugacy`) and the nonconjugacies in
   `G₃` and `G₅` (`not_isConj_q_w_g3`, `not_isConj_q_w_g5`, `not_isConj_n_b_g3`,
   `not_isConj_m_wc_g5`, `not_isConj_m_q_b_g5`).
2. The normal form for class-preserving automorphisms of `W` (`autcW_normal_form`) and triviality
   of `Out_c(G₃)` and `Out_c(G₅)` (`outc_g3_eq_bot`, `outc_g5_eq_bot`).

## Main declarations

- `Papers.«arxiv-2608.03254».semidirect_conjugacy`,
  `Papers.«arxiv-2608.03254».not_isConj_q_w_g3`, `Papers.«arxiv-2608.03254».not_isConj_q_w_g5`,
  `Papers.«arxiv-2608.03254».not_isConj_n_b_g3`, `Papers.«arxiv-2608.03254».not_isConj_m_wc_g5`,
  `Papers.«arxiv-2608.03254».not_isConj_m_q_b_g5`.
- `Papers.«arxiv-2608.03254».autcW_normal_form`,
  `Papers.«arxiv-2608.03254».outc_g3_eq_bot`, `Papers.«arxiv-2608.03254».outc_g5_eq_bot`.

## Source correspondence (`arXiv:2608.03254v1`)

- Section 3.2, `\label{lem:semidirectconjugacy}`: `semidirect_conjugacy`.
- `\label{lem:four-nonconjugacies}`, `\eqref{eq:qwnot}`–`\eqref{eq:mqbnot}`: `not_isConj_q_w_g3`,
  `not_isConj_q_w_g5`, `not_isConj_n_b_g3`, `not_isConj_m_wc_g5`, `not_isConj_m_q_b_g5`.
- `\label{lem:AutcWnormalform}`: `autcW_normal_form`.
- `\label{prop:Outc}`: `outc_g3_eq_bot`, `outc_g5_eq_bot`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_03254

/-! ### 1. Semidirect conjugacy test (`\label{lem:semidirectconjugacy}`) -/

/-- **Semidirect conjugacy test**: if `a * x` and `a' * x` are conjugate in `(P × R₀) ⋊ W` with
`P, R₀` abelian and `x` centralizing `P`, then `a'` lies in the `C_W(x)`-orbit of `a`. -/
theorem semidirect_conjugacy {W P R₀ : Type*} [Group W] [CommGroup P] [CommGroup R₀]
    {φP : W →* MulAut P} {φ₀ : W →* MulAut R₀} {φ : W →* MulAut (P × R₀)}
    (hφ : ∀ y z, φ y z = (φP y z.1, φ₀ y z.2)) {a a' : P} {x : W} (hx : φP x = 1)
    (hconj : IsConj (⟨(a, 1), x⟩ : (P × R₀) ⋊[φ] W) ⟨(a', 1), x⟩) :
    ∃ y ∈ Subgroup.centralizer {x}, a' = φP y a := by
  obtain ⟨⟨r, y⟩, hg⟩ := isConj_iff.mp hconj
  have hy : y ∈ Subgroup.centralizer {x} := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    have hr := congrArg SemidirectProduct.right hg
    simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right] at hr
    exact mul_inv_eq_iff_eq_mul.mp hr
  have hl := congrArg (fun z : (P × R₀) ⋊[φ] W ↦ z.left.1) hg
  simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
    SemidirectProduct.inv_left, hφ, Prod.fst_mul, Prod.fst_inv] at hl
  have hcancel : φP (y * x) ((φP y⁻¹) r.1⁻¹) = r.1⁻¹ := by
    rw [map_mul, MulAut.mul_apply, hx, MulAut.one_apply, ← MulAut.mul_apply, ← map_mul,
      mul_inv_cancel, map_one, MulAut.one_apply]
  rw [hcancel, mul_right_comm, mul_inv_cancel, one_mul] at hl
  exact ⟨y, hy, hl.symm⟩

private lemma semidirect_conjugacy_snd {W R₀ P : Type*} [Group W] [CommGroup R₀] [CommGroup P]
    {φ₀ : W →* MulAut R₀} {φP : W →* MulAut P} {φ : W →* MulAut (R₀ × P)}
    (hφ : ∀ y z, φ y z = (φ₀ y z.1, φP y z.2)) {a a' : P} {x : W} (hx : φP x = 1)
    (hconj : IsConj (⟨(1, a), x⟩ : (R₀ × P) ⋊[φ] W) ⟨(1, a'), x⟩) :
    ∃ y ∈ Subgroup.centralizer {x}, a' = φP y a := by
  obtain ⟨⟨r, y⟩, hg⟩ := isConj_iff.mp hconj
  have hy : y ∈ Subgroup.centralizer {x} := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    have hr := congrArg SemidirectProduct.right hg
    simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right] at hr
    exact mul_inv_eq_iff_eq_mul.mp hr
  have hl := congrArg (fun z : (R₀ × P) ⋊[φ] W ↦ z.left.2) hg
  simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
    SemidirectProduct.inv_left, hφ, Prod.snd_mul, Prod.snd_inv] at hl
  have hcancel : φP (y * x) ((φP y⁻¹) r.2⁻¹) = r.2⁻¹ := by
    rw [map_mul, MulAut.mul_apply, hx, MulAut.one_apply, ← MulAut.mul_apply, ← map_mul,
      mul_inv_cancel, map_one, MulAut.one_apply]
  rw [hcancel, mul_right_comm, mul_inv_cancel, one_mul] at hl
  exact ⟨y, hy, hl.symm⟩

/-! ### 2. Four nonconjugacies (`\label{lem:four-nonconjugacies}`) -/

private lemma w_eq_of_gens {G : Type*} [Group G] (f₁ f₂ : W →* G)
    (hw : f₁ wGen = f₂ wGen) (hb : f₁ bGen = f₂ bGen) (hc : f₁ cGen = f₂ cGen) :
    f₁ = f₂ := by
  ext1 y
  obtain ⟨i, j, k, rfl⟩ := exists_wNormalForm y
  simp only [map_mul, map_pow, hw, hb, hc]

private def pairActionHom {A B : Type*} [Group A] [Group B]
    (φ₁ : W →* MulAut A) (φ₂ : W →* MulAut B) : W →* MulAut (A × B) where
  toFun y := prodAut (φ₁ y) (φ₂ y)
  map_one' := by ext z <;> simp
  map_mul' y₁ y₂ := by ext z <;> simp [MulAut.mul_apply]

private def g3NAction : W →* MulAut NGroup :=
  liftFromW (commInvAut NGroup) 1 1 (by ext x : 1; simp [sq, MulAut.mul_apply]) (one_pow 2)
    (one_pow 2) (Commute.one_right _) (Commute.one_right _) (Commute.one_left _)

@[simp] private lemma g3NAction_wGen (n : NGroup) : g3NAction wGen n = n⁻¹ := by
  rw [g3NAction, liftFromW_wGen]; simp

@[simp] private lemma g3NAction_bGen : g3NAction bGen = 1 := liftFromW_bGen _ _ _ _ _ _ _ _ _
@[simp] private lemma g3NAction_cGen : g3NAction cGen = 1 := liftFromW_cGen _ _ _ _ _ _ _ _ _

private lemma g3Action_eq (r : ℕ) (y : W) (x : NGroup × QGroup r) :
    g3Action r y x = (g3NAction y x.1, hAction r y x.2) := by
  have heq : g3Action r = pairActionHom g3NAction (hAction r) := by
    apply w_eq_of_gens <;> ext z <;> simp [pairActionHom]
  rw [heq]; simp [pairActionHom]

private def g5MAction : W →* MulAut MGroup :=
  liftFromW (commInvAut MGroup) 1 (commInvAut MGroup)
    (by ext x : 1; simp [sq, MulAut.mul_apply]) (one_pow 2)
    (by ext x : 1; simp [sq, MulAut.mul_apply]) (Commute.one_right _)
    (Commute.refl _) (Commute.one_left _)

@[simp] private lemma g5MAction_wGen (m : MGroup) : g5MAction wGen m = m⁻¹ := by
  rw [g5MAction, liftFromW_wGen]; simp

@[simp] private lemma g5MAction_bGen : g5MAction bGen = 1 := liftFromW_bGen _ _ _ _ _ _ _ _ _

@[simp] private lemma g5MAction_cGen (m : MGroup) : g5MAction cGen m = m⁻¹ := by
  rw [g5MAction, liftFromW_cGen]; simp

private lemma g5Action_eq (r : ℕ) (y : W) (x : MGroup × QGroup r) :
    g5Action r y x = (g5MAction y x.1, hAction r y x.2) := by
  have heq : g5Action r = pairActionHom g5MAction (hAction r) := by
    apply w_eq_of_gens <;> ext z <;> simp [pairActionHom]
  rw [heq]; simp [pairActionHom]

private lemma fAction_eq_triple (r : ℕ) (y : W) (f : FGroup r) :
    fAction r y f = (g5MAction y f.1, g3NAction y f.2.1, hAction r y f.2.2) := by
  have heq : fAction r = pairActionHom g5MAction (pairActionHom g3NAction (hAction r)) := by
    apply w_eq_of_gens <;> ext z <;> simp [pairActionHom]
  rw [heq]; simp [pairActionHom]

/-- `q * w` and `q⁻¹ * w` are not conjugate in `G₃` when `1 < r` and `Nat.Coprime r 30`. -/
theorem not_isConj_q_w_g3 {r : ℕ} (hr : 1 < r) (hcop : Nat.Coprime r 30) :
    ¬ IsConj (⟨(1, qGen r), wGen⟩ : G3Group r) ⟨(1, (qGen r)⁻¹), wGen⟩ := by
  intro hconj
  obtain ⟨y, hy, hyq⟩ := semidirect_conjugacy_snd (g3Action_eq r) (hAction_wGen r) hconj
  rw [centralizer_wGen, Subgroup.mem_zpowers_iff] at hy
  obtain ⟨k, rfl⟩ := hy
  rw [map_zpow, hAction_wGen, one_zpow, MulAut.one_apply] at hyq
  exact qGen_ne_inv hr hcop hyq.symm

/-- `q * w` and `q⁻¹ * w` are not conjugate in `G₅` when `1 < r` and `Nat.Coprime r 30`. -/
theorem not_isConj_q_w_g5 {r : ℕ} (hr : 1 < r) (hcop : Nat.Coprime r 30) :
    ¬ IsConj (⟨(1, qGen r), wGen⟩ : G5Group r) ⟨(1, (qGen r)⁻¹), wGen⟩ := by
  intro hconj
  obtain ⟨y, hy, hyq⟩ := semidirect_conjugacy_snd (g5Action_eq r) (hAction_wGen r) hconj
  rw [centralizer_wGen, Subgroup.mem_zpowers_iff] at hy
  obtain ⟨k, rfl⟩ := hy
  rw [map_zpow, hAction_wGen, one_zpow, MulAut.one_apply] at hyq
  exact qGen_ne_inv hr hcop hyq.symm

/-- `n * b` and `n⁻¹ * b` are not conjugate in `G₃`. -/
theorem not_isConj_n_b_g3 (r : ℕ) :
    ¬ IsConj (⟨(nGen, 1), bGen⟩ : G3Group r) ⟨(nGen⁻¹, 1), bGen⟩ := by
  intro hconj
  obtain ⟨y, hy, hyn⟩ := semidirect_conjugacy (g3Action_eq r) g3NAction_bGen hconj
  have hle : Subgroup.centralizer {bGen} ≤ g3NAction.ker := by
    rw [centralizer_bGen, Subgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    · rw [SetLike.mem_coe, MonoidHom.mem_ker, ← wGen_pow_four, map_pow]
      ext a : 1; simp [pow_succ', MulAut.mul_apply]
    · simp [SetLike.mem_coe, MonoidHom.mem_ker]
    · simp [SetLike.mem_coe, MonoidHom.mem_ker]
  rw [MonoidHom.mem_ker.mp (hle hy), MulAut.one_apply] at hyn
  exact nGen_ne_inv hyn.symm

/-- `m * (w * c)` and `m⁻¹ * (w * c)` are not conjugate in `G₅`. -/
theorem not_isConj_m_wc_g5 (r : ℕ) :
    ¬ IsConj (⟨(mGen, 1), wGen * cGen⟩ : G5Group r) ⟨(mGen⁻¹, 1), wGen * cGen⟩ := by
  intro hconj
  have hwc : g5MAction (wGen * cGen) = 1 := by
    rw [map_mul]; ext a : 1; simp [MulAut.mul_apply]
  obtain ⟨y, hy, hym⟩ := semidirect_conjugacy (g5Action_eq r) hwc hconj
  rw [centralizer_wGen_mul_cGen, Subgroup.mem_zpowers_iff] at hy
  obtain ⟨k, rfl⟩ := hy
  rw [map_zpow, hwc, one_zpow, MulAut.one_apply] at hym
  exact mGen_ne_inv hym.symm

/-- `m * q * b` and `m⁻¹ * q * b` are not conjugate in `G₅` when `1 < r` and
`Nat.Coprime r 30`. -/
theorem not_isConj_m_q_b_g5 {r : ℕ} (hr : 1 < r) (hcop : Nat.Coprime r 30) :
    ¬ IsConj (⟨(mGen, qGen r), bGen⟩ : G5Group r) ⟨(mGen⁻¹, qGen r), bGen⟩ := by
  intro hconj
  obtain ⟨⟨s, y⟩, hg⟩ := isConj_iff.mp hconj
  have hyb : y ∈ Subgroup.centralizer {bGen} := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    have hrt := congrArg SemidirectProduct.right hg
    simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right] at hrt
    exact mul_inv_eq_iff_eq_mul.mp hrt
  have hl := congrArg SemidirectProduct.left hg
  simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
    SemidirectProduct.inv_left] at hl
  have hcancel : g5Action r (y * bGen) (g5Action r y⁻¹ s⁻¹) = s⁻¹ := by
    rw [map_mul, MulAut.mul_apply, g5Action_bGen, MulAut.one_apply,
      ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
  rw [hcancel, mul_right_comm, mul_inv_cancel, one_mul] at hl
  have hyq : y ∈ centralizerQ r := by
    rw [mem_centralizerQ_iff, fAction_eq_triple]; dsimp only; rw [map_one, map_one]
    have hq := congrArg Prod.snd hl
    rw [g5Action_eq] at hq
    dsimp only at hq
    exact Prod.ext rfl (Prod.ext rfl hq)
  have hym : y ∈ centralizerM :=
    closure_zGen_bGen_le_centralizerM
      ((centralizerQ_inf_centralizer_bGen hr hcop) ▸ ⟨hyq, hyb⟩)
  have hfix : g5MAction y mGen = mGen := by
    rw [mem_centralizerM_iff, fAction_eq_triple] at hym
    exact congrArg Prod.fst hym
  have hm := congrArg Prod.fst hl
  rw [g5Action_eq] at hm; dsimp only at hm
  exact mGen_ne_inv (hm.symm.trans hfix).symm

/-! ### 3. `Autc(W)` normal form (`\label{lem:AutcWnormalform}`) -/

private lemma commute_wGen_sq_cGen : Commute (wGen ^ 2) cGen := by
  rw [commute_iff_eq]
  have hwc : cGen * wGen ^ 2 * cGen = wGen ^ 2 := by
    calc
      cGen * wGen ^ 2 * cGen
          = cGen * wGen * 1 * wGen * cGen := by rw [sq]; group
      _ = cGen * wGen * (cGen * cGen) * wGen * cGen := by rw [cGen_mul_cGen]
      _ = (cGen * wGen * cGen) * (cGen * wGen * cGen) := by group
      _ = wGen ^ 5 * wGen ^ 5 := by rw [cGen_mul_wGen_mul_cGen]
      _ = wGen ^ 8 * wGen ^ 2 := by rw [← pow_add, ← pow_add]
      _ = wGen ^ 2 := by rw [wGen_pow_eight, one_mul]
  calc
    wGen ^ 2 * cGen = (cGen * wGen ^ 2 * cGen) * cGen := by rw [hwc]
    _ = cGen * wGen ^ 2 := by rw [mul_assoc, cGen_mul_cGen, mul_one]

private lemma bGen_conj_wGen_zpow (s : ℤ) : bGen * wGen ^ s * bGen = wGen ^ (-s) := by
  calc
    bGen * wGen ^ s * bGen = bGen * (bGen * wGen ^ (-s)) := by rw [mul_assoc, wGen_zpow_mul_bGen]
    _ = wGen ^ (-s) := by rw [← mul_assoc, bGen_mul_bGen, one_mul]

private lemma conj_bGen_normalForm (x : W) :
    ∃ s : ℤ, x⁻¹ * bGen * x = (wGen ^ 2) ^ s * bGen := by
  obtain ⟨i, j, k, rfl⟩ := exists_wNormalForm x
  have hbc : bGen ^ (j : ℕ) * cGen ^ (k : ℕ) ∈ Subgroup.centralizer {bGen} := by
    rw [centralizer_bGen]
    exact mul_mem (pow_mem (Subgroup.subset_closure (by simp)) _)
      (pow_mem (Subgroup.subset_closure (by simp)) _)
  have hbc_comm : (bGen ^ (j : ℕ) * cGen ^ (k : ℕ))⁻¹ * bGen *
      (bGen ^ (j : ℕ) * cGen ^ (k : ℕ)) = bGen := by
    have hcm : (bGen ^ (j : ℕ) * cGen ^ (k : ℕ)) * bGen =
        bGen * (bGen ^ (j : ℕ) * cGen ^ (k : ℕ)) := Subgroup.mem_centralizer_singleton_iff.mp hbc
    rw [mul_assoc, ← hcm, inv_mul_cancel_left]
  have hw_conj : (wGen ^ (i : ℕ))⁻¹ * bGen * wGen ^ (i : ℕ) =
      (wGen ^ 2) ^ (-(i : ℤ)) * bGen := by
    have hcomm := wGen_zpow_mul_bGen (-(i : ℤ))
    rw [neg_neg] at hcomm
    calc
      (wGen ^ (i : ℕ))⁻¹ * bGen * wGen ^ (i : ℕ)
          = wGen ^ (-(i : ℤ)) * (bGen * wGen ^ ((i : ℕ) : ℤ)) := by
            rw [zpow_neg, zpow_natCast, mul_assoc]
      _ = wGen ^ (-(i : ℤ)) * (wGen ^ (-(i : ℤ)) * bGen) := by rw [← hcomm]
      _ = (wGen ^ 2) ^ (-(i : ℤ)) * bGen := by
          rw [← mul_assoc, ← zpow_add, ← zpow_natCast wGen 2, ← zpow_mul]
          congr 1; ring
  have hc_w2 :
      ∀ t : ℤ, (cGen ^ (k : ℕ))⁻¹ * (wGen ^ 2) ^ t * cGen ^ (k : ℕ) = (wGen ^ 2) ^ t := by
    intro t
    have hcm : Commute ((wGen ^ 2) ^ t) (cGen ^ (k : ℕ)) :=
      (commute_wGen_sq_cGen.zpow_left t).pow_right (k : ℕ)
    rw [mul_assoc, hcm.eq, inv_mul_cancel_left]
  have hb_w2 : (bGen ^ (j : ℕ))⁻¹ * (wGen ^ 2) ^ (-(i : ℤ)) * bGen ^ (j : ℕ) =
      (wGen ^ 2) ^ ((-1 : ℤ) ^ (j : ℕ) * -(i : ℤ)) := by
    induction (j : ℕ) with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, show (bGen ^ j * bGen)⁻¹ * (wGen ^ 2) ^ (-(i : ℤ)) * (bGen ^ j * bGen) =
        bGen⁻¹ * ((bGen ^ j)⁻¹ * (wGen ^ 2) ^ (-(i : ℤ)) * bGen ^ j) * bGen by group, ih,
        bGen_inv, ← zpow_natCast wGen 2, ← zpow_mul, ← zpow_mul, bGen_conj_wGen_zpow, pow_succ']
      congr 1; ring
  refine ⟨(-1 : ℤ) ^ (j : ℕ) * -(i : ℤ), ?_⟩
  calc
    (wGen ^ (i : ℕ) * bGen ^ (j : ℕ) * cGen ^ (k : ℕ))⁻¹ * bGen *
        (wGen ^ (i : ℕ) * bGen ^ (j : ℕ) * cGen ^ (k : ℕ))
        = (bGen ^ (j : ℕ) * cGen ^ (k : ℕ))⁻¹ * ((wGen ^ (i : ℕ))⁻¹ * bGen * wGen ^ (i : ℕ)) *
            (bGen ^ (j : ℕ) * cGen ^ (k : ℕ)) := by group
    _ = ((bGen ^ (j : ℕ) * cGen ^ (k : ℕ))⁻¹ * (wGen ^ 2) ^ (-(i : ℤ)) *
            (bGen ^ (j : ℕ) * cGen ^ (k : ℕ))) *
          ((bGen ^ (j : ℕ) * cGen ^ (k : ℕ))⁻¹ * bGen * (bGen ^ (j : ℕ) * cGen ^ (k : ℕ))) := by
        rw [hw_conj]; group
    _ = (wGen ^ 2) ^ ((-1 : ℤ) ^ (j : ℕ) * -(i : ℤ)) * bGen := by
        rw [hbc_comm, show (bGen ^ (j : ℕ) * cGen ^ (k : ℕ))⁻¹ * (wGen ^ 2) ^ (-(i : ℤ)) *
            (bGen ^ (j : ℕ) * cGen ^ (k : ℕ)) =
          (cGen ^ (k : ℕ))⁻¹ * ((bGen ^ (j : ℕ))⁻¹ * (wGen ^ 2) ^ (-(i : ℤ)) * bGen ^ (j : ℕ)) *
            cGen ^ (k : ℕ) by group, hb_w2, hc_w2]

/-- Normal form for class-preserving automorphisms of `W`: after composing with an inner
automorphism `MulAut.conj u`, `w` and `b` are fixed and `c` maps to `c` or `z * c`. -/
theorem autcW_normal_form {φ : MulAut W} (hφ : φ ∈ MulAut.classPreservingSubgroup W) :
    ∃ u : W, (MulAut.conj u * φ) wGen = wGen ∧ (MulAut.conj u * φ) bGen = bGen ∧
      ((MulAut.conj u * φ) cGen = cGen ∨ (MulAut.conj u * φ) cGen = zGen * cGen) := by
  rw [MulAut.mem_classPreservingSubgroup_iff] at hφ
  obtain ⟨u₁, hu₁⟩ := isConj_iff.mp (hφ wGen)
  let φ₁ : MulAut W := MulAut.conj u₁ * φ
  have hφ₁ : φ₁ ∈ MulAut.classPreservingSubgroup W :=
    (MulAut.conj_mul_mem_classPreservingSubgroup_iff u₁).mpr
      (MulAut.mem_classPreservingSubgroup_iff.mpr hφ)
  have hw₁ : φ₁ wGen = wGen := hu₁
  obtain ⟨g, hg⟩ := isConj_iff.mp (MulAut.mem_classPreservingSubgroup_iff.mp hφ₁ bGen)
  have hbg : φ₁ bGen = g⁻¹ * bGen * g := by
    calc
      φ₁ bGen = g⁻¹ * (g * φ₁ bGen * g⁻¹) * g := by group
      _ = g⁻¹ * bGen * g := by rw [hg]
  obtain ⟨s, hs⟩ := conj_bGen_normalForm g
  let u₂ : W := wGen ^ (-s)
  let φ₂ : MulAut W := MulAut.conj u₂ * φ₁
  have hφ₂ : φ₂ ∈ MulAut.classPreservingSubgroup W :=
    (MulAut.conj_mul_mem_classPreservingSubgroup_iff u₂).mpr hφ₁
  have hw₂ : φ₂ wGen = wGen := by
    change wGen ^ (-s) * φ₁ wGen * (wGen ^ (-s))⁻¹ = wGen
    rw [hw₁, (Commute.zpow_left (Commute.refl wGen) (-s)).eq, mul_inv_cancel_right]
  have hb₂ : φ₂ bGen = bGen := by
    change u₂ * φ₁ bGen * u₂⁻¹ = bGen
    rw [hbg, hs]
    have hwb : wGen ^ (-s) * bGen = bGen * wGen ^ s := by
      have h := wGen_zpow_mul_bGen (-s); rwa [neg_neg] at h
    calc
      wGen ^ (-s) * ((wGen ^ 2) ^ s * bGen) * (wGen ^ (-s))⁻¹
          = wGen ^ (-s) * (wGen ^ (2 * s)) * (bGen * wGen ^ s) := by
            rw [← zpow_natCast wGen 2, ← zpow_mul, ← zpow_neg, neg_neg]; group
      _ = wGen ^ (-s) * wGen ^ (2 * s) * (wGen ^ (-s) * bGen) := by rw [← hwb]
      _ = bGen := by
            rw [← mul_assoc, ← zpow_add, ← zpow_add,
              show -s + 2 * s + -s = 0 by ring, zpow_zero, one_mul]
  obtain ⟨h, hh⟩ := isConj_iff.mp (MulAut.mem_classPreservingSubgroup_iff.mp hφ₂ cGen)
  have hch : φ₂ cGen = h⁻¹ * cGen * h := by
    calc
      φ₂ cGen = h⁻¹ * (h * φ₂ cGen * h⁻¹) * h := by group
      _ = h⁻¹ * cGen * h := by rw [hh]
  have hc_pair : φ₂ cGen = cGen ∨ φ₂ cGen = zGen * cGen := by
    rw [hch]
    obtain ⟨i, j, k, rfl⟩ := exists_wNormalForm h
    rw [conj_cGen_normalForm, show wGen ^ (4 * (i : ℕ)) = zGen ^ (i : ℕ) by
      rw [zGen_def, pow_mul]]
    induction (i : ℕ) with
    | zero => left; simp
    | succ t ih =>
      rcases ih with ht | ht
      · right; rw [pow_succ', mul_assoc, ht]
      · left; rw [pow_succ', mul_assoc, ht, ← mul_assoc, ← sq, zGen_sq, one_mul]
  refine ⟨u₂ * u₁, ?_, ?_, ?_⟩
  · simpa [φ₂, φ₁, map_mul, mul_assoc] using hw₂
  · simpa [φ₂, φ₁, map_mul, mul_assoc] using hb₂
  · simpa [φ₂, φ₁, map_mul, mul_assoc] using hc_pair

/-! ### 4. `Outc(G₃) = 1` and `Outc(G₅) = 1` (`\label{prop:Outc}`) -/

private lemma normalize_classPreserving_semidirect {A : Type*} [CommGroup A] [Finite A]
    {φA : W →* MulAut A} (hodd : ¬ 2 ∣ Nat.card A) {φ : MulAut (A ⋊[φA] W)}
    (hφ : φ ∈ MulAut.classPreservingSubgroup (A ⋊[φA] W)) :
    ∃ g : A ⋊[φA] W,
      (MulAut.conj g * φ) ∈ MulAut.classPreservingSubgroup (A ⋊[φA] W) ∧
      (MulAut.conj g * φ) (SemidirectProduct.inr wGen) = SemidirectProduct.inr wGen ∧
      (MulAut.conj g * φ) (SemidirectProduct.inr bGen) = SemidirectProduct.inr bGen ∧
      ((MulAut.conj g * φ) (SemidirectProduct.inr cGen) = SemidirectProduct.inr cGen ∨
        (MulAut.conj g * φ) (SemidirectProduct.inr cGen) =
          SemidirectProduct.inr (zGen * cGen)) := by
  let X := A ⋊[φA] W
  have : Finite X := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let Wsub : Subgroup X := (SemidirectProduct.inr : W →* X).range
  have hinr : Function.Injective (SemidirectProduct.inr : W →* X) :=
    @SemidirectProduct.inr_injective A W _ _ φA
  have hWcard : Nat.card Wsub = 32 := by
    have hcard := Nat.card_congr (Equiv.ofBijective
      (fun w : W ↦ (⟨SemidirectProduct.inr w, ⟨w, rfl⟩⟩ : Wsub))
      ⟨fun _ _ h ↦ hinr (congrArg Subtype.val h),
       fun ⟨_, w, hw⟩ ↦ ⟨w, Subtype.ext hw⟩⟩)
    rw [← hcard, natCard_W]
  have hP2 : IsPGroup 2 Wsub := IsPGroup.of_card (n := 5) (by rw [hWcard]; rfl)
  have hXcard : Nat.card X = Nat.card A * 32 := by
    dsimp only [X]; rw [SemidirectProduct.card, natCard_W]
  have hidx : Wsub.index = Nat.card A := by
    have hmul := Subgroup.index_mul_card Wsub
    rw [hXcard, hWcard] at hmul
    omega
  have hndvd : ¬ 2 ∣ Wsub.index := hidx ▸ hodd
  let P : Sylow 2 X := hP2.toSylow hndvd
  obtain ⟨g₁, hg₁_cls, hg₁_map⟩ :=
    MulAut.exists_conj_mul_mem_classPreservingSubgroup_and_map_sylow_eq 2 P hφ
  let ψ₁ : MulAut X := MulAut.conj g₁ * φ
  have hWstab : Wsub.map ψ₁.toMonoidHom = Wsub := by
    simpa [P, IsPGroup.toSylow_coe] using hg₁_map
  have hmem_W (y : W) : ψ₁ (SemidirectProduct.inr y) ∈ Wsub := by
    rw [← hWstab]; exact ⟨SemidirectProduct.inr y, ⟨y, rfl⟩, rfl⟩
  have hinr_right {x : X} (hx : x ∈ Wsub) : SemidirectProduct.inr x.right = x := by
    obtain ⟨w, rfl⟩ := hx; rfl
  have hsymm (w : W) : ψ₁.symm (SemidirectProduct.inr w) ∈ Wsub := by
    obtain ⟨z, hz, hzw⟩ := Subgroup.mem_map.mp (by rw [hWstab]; exact ⟨w, rfl⟩)
    rw [← hzw]; change ψ₁.symm (ψ₁ z) ∈ Wsub; rw [ψ₁.symm_apply_apply]; exact hz
  let ψW : MulAut W :=
    { toFun := fun y ↦ (ψ₁ (SemidirectProduct.inr y)).right
      invFun := fun y ↦ (ψ₁.symm (SemidirectProduct.inr y)).right
      left_inv := fun y ↦ by
        apply hinr
        rw [hinr_right (hsymm _), hinr_right (hmem_W y), ψ₁.symm_apply_apply]
      right_inv := fun y ↦ by
        apply hinr
        rw [hinr_right (hmem_W _), hinr_right (hsymm y), ψ₁.apply_symm_apply]
      map_mul' := fun y₁ y₂ ↦ by
        apply hinr
        rw [hinr_right (hmem_W (y₁ * y₂)), map_mul, map_mul, map_mul,
          hinr_right (hmem_W y₁), hinr_right (hmem_W y₂)] }
  have hψW : ψW ∈ MulAut.classPreservingSubgroup W := by
    rw [MulAut.mem_classPreservingSubgroup_iff]; intro y
    obtain ⟨g, hg⟩ := isConj_iff.mp
      (MulAut.mem_classPreservingSubgroup_iff.mp hg₁_cls (SemidirectProduct.inr y))
    exact isConj_iff.mpr ⟨SemidirectProduct.rightHom g, by
      change SemidirectProduct.rightHom g *
          SemidirectProduct.rightHom ((MulAut.conj g₁ * φ) (SemidirectProduct.inr y)) *
          SemidirectProduct.rightHom g⁻¹ = y
      rw [← map_mul, ← map_mul, hg]; rfl⟩
  obtain ⟨u, hw, hb, hc⟩ := autcW_normal_form hψW
  refine ⟨SemidirectProduct.inr u * g₁, ?_, ?_, ?_, ?_⟩
  · rw [map_mul, mul_assoc]
    exact (MulAut.conj_mul_mem_classPreservingSubgroup_iff _).mpr hg₁_cls
  · rw [map_mul, mul_assoc]
    change SemidirectProduct.inr u * ψ₁ (SemidirectProduct.inr wGen) *
        (SemidirectProduct.inr u)⁻¹ = SemidirectProduct.inr wGen
    rw [← hinr_right (hmem_W wGen), ← map_inv, ← map_mul, ← map_mul]
    exact congrArg SemidirectProduct.inr hw
  · rw [map_mul, mul_assoc]
    change SemidirectProduct.inr u * ψ₁ (SemidirectProduct.inr bGen) *
        (SemidirectProduct.inr u)⁻¹ = SemidirectProduct.inr bGen
    rw [← hinr_right (hmem_W bGen), ← map_inv, ← map_mul, ← map_mul]
    exact congrArg SemidirectProduct.inr hb
  · rw [map_mul, mul_assoc]
    change SemidirectProduct.inr u * ψ₁ (SemidirectProduct.inr cGen) *
        (SemidirectProduct.inr u)⁻¹ = SemidirectProduct.inr cGen ∨
      SemidirectProduct.inr u * ψ₁ (SemidirectProduct.inr cGen) *
        (SemidirectProduct.inr u)⁻¹ = SemidirectProduct.inr (zGen * cGen)
    rw [← hinr_right (hmem_W cGen), ← map_inv, ← map_mul, ← map_mul]
    rcases hc with hc1 | hc2
    · left; exact congrArg SemidirectProduct.inr hc1
    · right; exact congrArg SemidirectProduct.inr hc2

private lemma eq_conj_inl_of_isConj {A : Type*} [CommGroup A] {φA : W →* MulAut A}
    {a : A} {x : A ⋊[φA] W} (h : IsConj x (SemidirectProduct.inl a)) :
    ∃ y : W, x = SemidirectProduct.inl (φA y a) := by
  obtain ⟨⟨s, y⟩, hg⟩ := isConj_iff.mp h
  have hx : x = ⟨s, y⟩⁻¹ * SemidirectProduct.inl a * ⟨s, y⟩ := by
    calc
      x = ⟨s, y⟩⁻¹ * (⟨s, y⟩ * x * ⟨s, y⟩⁻¹) * ⟨s, y⟩ := by group
      _ = ⟨s, y⟩⁻¹ * SemidirectProduct.inl a * ⟨s, y⟩ := by rw [hg]
  refine ⟨y⁻¹, ?_⟩
  rw [hx]; apply SemidirectProduct.ext
  · simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left]
  · simp

private lemma orbit_of_inv_gens {A : Type*} [Group A] (φ : W →* MulAut A)
    (hw : ∀ a, φ wGen a = a ∨ φ wGen a = a⁻¹) (hb : ∀ a, φ bGen a = a)
    (hc : ∀ a, φ cGen a = a ∨ φ cGen a = a⁻¹) (y : W) (a : A) :
    φ y a = a ∨ φ y a = a⁻¹ := by
  have hstep : ∀ g : W, (∀ x, φ g x = x ∨ φ g x = x⁻¹) →
      ∀ t x, (φ g ^ t) x = x ∨ (φ g ^ t) x = x⁻¹ := by
    intro g hg t; induction t with
    | zero => intro x; left; simp
    | succ t ih =>
      intro x; rcases ih x with h | h
      · rw [pow_succ', MulAut.mul_apply, h]; exact hg x
      · rcases hg x⁻¹ with h1 | h1
        · right; rw [pow_succ', MulAut.mul_apply, h, h1]
        · left; rw [pow_succ', MulAut.mul_apply, h, h1, inv_inv]
  obtain ⟨i, j, k, rfl⟩ := exists_wNormalForm y
  simp only [map_mul, map_pow, MulAut.mul_apply]
  have h1 : ∀ t x, (φ bGen ^ t) x = x := by
    intro t; induction t with
    | zero => intro x; simp
    | succ t ih => intro x; rw [pow_succ', MulAut.mul_apply, ih, hb]
  rcases hstep cGen hc (k : ℕ) a with hc1 | hc1 <;> rw [hc1, h1]
  · exact hstep wGen hw (i : ℕ) a
  · rcases hstep wGen hw (i : ℕ) a⁻¹ with hw1 | hw1
    · right; exact hw1
    · left; simpa using hw1

private lemma g3NAction_orbit (y : W) (a : NGroup) :
    g3NAction y a = a ∨ g3NAction y a = a⁻¹ :=
  orbit_of_inv_gens g3NAction (fun _ ↦ Or.inr (g3NAction_wGen _)) (fun _ ↦ by simp)
    (fun _ ↦ by simp) y a

private lemma g5MAction_orbit (y : W) (a : MGroup) :
    g5MAction y a = a ∨ g5MAction y a = a⁻¹ :=
  orbit_of_inv_gens g5MAction (fun _ ↦ Or.inr (g5MAction_wGen _)) (fun _ ↦ by simp)
    (fun _ ↦ Or.inr (g5MAction_cGen _)) y a

private lemma hAction_orbit (r : ℕ) (y : W) (q : QGroup r) :
    hAction r y q = q ∨ hAction r y q = q⁻¹ :=
  orbit_of_inv_gens (hAction r) (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun _ ↦ Or.inr (hAction_cGen_apply r _)) y q

private lemma odd_of_coprime_thirty {r : ℕ} (hcop : Nat.Coprime r 30) : Odd r := by
  rw [Nat.odd_iff]
  have h2 : Nat.Coprime r 2 := hcop.coprime_dvd_right (by decide : 2 ∣ 30)
  rcases Nat.mod_two_eq_zero_or_one r with h0 | h1
  · exfalso; have hd := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) dvd_rfl
    rw [h2.gcd_eq_one] at hd; omega
  · exact h1

/-- `Out_c(G₃) = ⊥` when `1 < r` and `Nat.Coprime r 30`. -/
theorem outc_g3_eq_bot {r : ℕ} (hr : 1 < r) (hcop : Nat.Coprime r 30) :
    MulAut.OutAut.classPreservingSubgroup (G3Group r) = ⊥ := by
  rw [MulAut.OutAut.classPreservingSubgroup_eq_bot_iff]
  intro φ hφ
  have : NeZero r := ⟨by omega⟩
  have hodd : ¬ 2 ∣ Nat.card (NGroup × QGroup r) := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_multiplicative, Fintype.card_multiplicative, ZMod.card, ZMod.card]
    have hodd3r : Odd (3 * r) := (by decide : Odd 3).mul (odd_of_coprime_thirty hcop)
    intro h2; exact Nat.not_even_iff_odd.mpr hodd3r (even_iff_two_dvd.mpr h2)
  obtain ⟨g, hψ_cls, hψw, hψb, hψc⟩ := normalize_classPreserving_semidirect hodd hφ
  let ψ : MulAut (G3Group r) := MulAut.conj g * φ
  have hq_pair : ψ (SemidirectProduct.inl (1, qGen r)) = SemidirectProduct.inl (1, qGen r) ∨
      ψ (SemidirectProduct.inl (1, qGen r)) = SemidirectProduct.inl (1, (qGen r)⁻¹) := by
    obtain ⟨y, hy⟩ := eq_conj_inl_of_isConj
      (MulAut.mem_classPreservingSubgroup_iff.mp hψ_cls (SemidirectProduct.inl (1, qGen r)))
    rw [hy, g3Action_eq]; dsimp only; rw [map_one]
    rcases hAction_orbit r y (qGen r) with hq | hq
    · left; rw [hq]
    · right; rw [hq]
  have hq_fix : ψ (SemidirectProduct.inl (1, qGen r)) = SemidirectProduct.inl (1, qGen r) := by
    rcases hq_pair with hq | hq
    · exact hq
    · exfalso; apply not_isConj_q_w_g3 hr hcop
      have hqw : ψ ⟨(1, qGen r), wGen⟩ = ⟨(1, (qGen r)⁻¹), wGen⟩ := by
        rw [show (⟨(1, qGen r), wGen⟩ : G3Group r) =
            SemidirectProduct.inl (1, qGen r) * SemidirectProduct.inr wGen by ext <;> simp,
          map_mul, hq, hψw]; ext <;> simp
      exact (hqw ▸ MulAut.mem_classPreservingSubgroup_iff.mp hψ_cls ⟨(1, qGen r), wGen⟩).symm
  have hn_pair : ψ (SemidirectProduct.inl (nGen, 1)) = SemidirectProduct.inl (nGen, 1) ∨
      ψ (SemidirectProduct.inl (nGen, 1)) = SemidirectProduct.inl (nGen⁻¹, 1) := by
    obtain ⟨y, hy⟩ := eq_conj_inl_of_isConj
      (MulAut.mem_classPreservingSubgroup_iff.mp hψ_cls (SemidirectProduct.inl (nGen, 1)))
    rw [hy, g3Action_eq]; dsimp only; rw [map_one]
    rcases g3NAction_orbit y nGen with hn | hn
    · left; rw [hn]
    · right; rw [hn]
  have hψ_one : ψ = 1 := by
    rcases hψc with hc | hc
    · have hn_fix : ψ (SemidirectProduct.inl (nGen, 1)) = SemidirectProduct.inl (nGen, 1) := by
        rcases hn_pair with hn | hn
        · exact hn
        · exfalso; apply not_isConj_n_b_g3 r
          have hnb : ψ ⟨(nGen, 1), bGen⟩ = ⟨(nGen⁻¹, 1), bGen⟩ := by
            rw [show (⟨(nGen, 1), bGen⟩ : G3Group r) =
                SemidirectProduct.inl (nGen, 1) * SemidirectProduct.inr bGen by ext <;> simp,
              map_mul, hn, hψb]; ext <;> simp
          exact (hnb ▸ MulAut.mem_classPreservingSubgroup_iff.mp hψ_cls ⟨(nGen, 1), bGen⟩).symm
      apply MulEquiv.ext; intro x
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (zpowers_nGen ▸ Subgroup.mem_top x.left.1)
      obtain ⟨l, hl⟩ :=
        Subgroup.mem_zpowers_iff.mp (zpowers_qGen r ▸ Subgroup.mem_top x.left.2)
      obtain ⟨i, j, m, hrw⟩ := exists_wNormalForm x.right
      have hdecomp : x = (SemidirectProduct.inl (nGen, 1)) ^ k *
          (SemidirectProduct.inl (1, qGen r)) ^ l *
          ((SemidirectProduct.inr wGen) ^ (i : ℕ) * (SemidirectProduct.inr bGen) ^ (j : ℕ) *
            (SemidirectProduct.inr cGen) ^ (m : ℕ)) := by
        rw [← map_zpow, ← map_zpow, ← map_pow, ← map_pow, ← map_pow, ← map_mul, ← map_mul,
          ← map_mul, ← hrw]; ext <;> simp [hk, hl]
      nth_rw 1 [hdecomp]
      rw [map_mul, map_mul, map_zpow, map_zpow, map_mul, map_mul, map_pow, map_pow,
        map_pow, hn_fix, hq_fix, hψw, hψb, hc, ← hdecomp]; rfl
    · exfalso
      have hn_inv : ψ (SemidirectProduct.inl (nGen, 1)) = SemidirectProduct.inl (nGen⁻¹, 1) := by
        have hnc_conj := MulAut.mem_classPreservingSubgroup_iff.mp hψ_cls ⟨(nGen, 1), cGen⟩
        rcases hn_pair with hn | hn
        · exfalso
          have hnc : ψ ⟨(nGen, 1), cGen⟩ = ⟨(nGen, 1), zGen * cGen⟩ := by
            rw [show (⟨(nGen, 1), cGen⟩ : G3Group r) =
                SemidirectProduct.inl (nGen, 1) * SemidirectProduct.inr cGen by ext <;> simp,
              map_mul, hn, hc]; ext <;> simp
          rw [hnc] at hnc_conj
          obtain ⟨⟨s, y⟩, hy⟩ := isConj_iff.mp hnc_conj
          have hcy : y⁻¹ * cGen * y = zGen * cGen := by
            have hrt := congrArg SemidirectProduct.right hy
            simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right] at hrt
            calc
              y⁻¹ * cGen * y = y⁻¹ * (y * (zGen * cGen) * y⁻¹) * y := by rw [hrt]
              _ = zGen * cGen := by group
          have hne := congrArg (fun z ↦ (toG3Hom r z).left.1)
            (conj_nElem_of_conj_cGen_eq_zGen_mul_cGen r hcy)
          have hleft : (⟨s, y⟩ * ⟨(nGen, 1), zGen * cGen⟩ * ⟨s, y⟩⁻¹ : G3Group r).left.1 =
              g3NAction y nGen := by
            simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
              SemidirectProduct.inv_left, g3Action_eq, Prod.fst_mul, Prod.fst_inv]
            have hzc : g3NAction (zGen * cGen) = 1 := by
              rw [map_mul, g3NAction_cGen, mul_one, ← wGen_pow_four, map_pow]
              ext a : 1; simp [pow_succ', MulAut.mul_apply]
            have hcancel : g3NAction (y * (zGen * cGen)) (g3NAction y⁻¹ s.1⁻¹) = s.1⁻¹ := by
              rw [map_mul, MulAut.mul_apply, hzc, MulAut.one_apply, ← MulAut.mul_apply,
                ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
            rw [hcancel, mul_right_comm, mul_inv_cancel, one_mul]
          have hl2 := congrArg (fun z : G3Group r ↦ z.left.1) hy
          rw [hleft] at hl2
          have hto3 : (toG3Hom r ((SemidirectProduct.inr y : VerbekenGroup r)⁻¹ * nElem r *
              SemidirectProduct.inr y)).left.1 = g3NAction y nGen := by
            rw [map_mul, map_mul, map_inv,
              show toG3Hom r (nElem r) = SemidirectProduct.inl (nGen, 1) by
                ext <;> simp [nElem_def],
              show toG3Hom r (SemidirectProduct.inr y) = SemidirectProduct.inr y by ext <;> simp]
            have hconj_n : (SemidirectProduct.inr y : G3Group r)⁻¹ *
                SemidirectProduct.inl (nGen, 1) * SemidirectProduct.inr y =
                SemidirectProduct.inl (g3Action r y (nGen, 1)) := by
              apply SemidirectProduct.ext <;> simp [g3Action_eq]
            rw [hconj_n]; simp [g3Action_eq]
          rw [hto3] at hne
          rw [show toG3Hom r (nElem r)⁻¹ = SemidirectProduct.inl (nGen⁻¹, 1) by
            ext <;> simp [nElem_def]] at hne
          exact nGen_ne_inv (hl2.symm.trans hne)
        · exact hn
      apply not_isConj_n_b_g3 r
      have hnb : ψ ⟨(nGen, 1), bGen⟩ = ⟨(nGen⁻¹, 1), bGen⟩ := by
        rw [show (⟨(nGen, 1), bGen⟩ : G3Group r) =
            SemidirectProduct.inl (nGen, 1) * SemidirectProduct.inr bGen by ext <;> simp,
          map_mul, hn_inv, hψb]; ext <;> simp
      exact (hnb ▸ MulAut.mem_classPreservingSubgroup_iff.mp hψ_cls ⟨(nGen, 1), bGen⟩).symm
  have hinner : MulAut.conj g * φ ∈ MulAut.innerAut (G3Group r) := by
    change ψ ∈ _; rw [hψ_one]; exact one_mem _
  exact (MulAut.innerAut (G3Group r)).mul_mem_cancel_left ⟨g, rfl⟩ |>.mp hinner

/-- `Out_c(G₅) = ⊥` when `1 < r` and `Nat.Coprime r 30`. -/
theorem outc_g5_eq_bot {r : ℕ} (hr : 1 < r) (hcop : Nat.Coprime r 30) :
    MulAut.OutAut.classPreservingSubgroup (G5Group r) = ⊥ := by
  rw [MulAut.OutAut.classPreservingSubgroup_eq_bot_iff]
  intro φ hφ
  have : NeZero r := ⟨by omega⟩
  have hodd : ¬ 2 ∣ Nat.card (MGroup × QGroup r) := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_multiplicative, Fintype.card_multiplicative, ZMod.card, ZMod.card]
    have hodd5r : Odd (5 * r) := (by decide : Odd 5).mul (odd_of_coprime_thirty hcop)
    intro h2; exact Nat.not_even_iff_odd.mpr hodd5r (even_iff_two_dvd.mpr h2)
  obtain ⟨g, hψ_cls, hψw, hψb, hψc⟩ := normalize_classPreserving_semidirect hodd hφ
  let ψ : MulAut (G5Group r) := MulAut.conj g * φ
  have hq_pair : ψ (SemidirectProduct.inl (1, qGen r)) = SemidirectProduct.inl (1, qGen r) ∨
      ψ (SemidirectProduct.inl (1, qGen r)) = SemidirectProduct.inl (1, (qGen r)⁻¹) := by
    obtain ⟨y, hy⟩ := eq_conj_inl_of_isConj
      (MulAut.mem_classPreservingSubgroup_iff.mp hψ_cls (SemidirectProduct.inl (1, qGen r)))
    rw [hy, g5Action_eq]; dsimp only; rw [map_one]
    rcases hAction_orbit r y (qGen r) with hq | hq
    · left; rw [hq]
    · right; rw [hq]
  have hq_fix : ψ (SemidirectProduct.inl (1, qGen r)) = SemidirectProduct.inl (1, qGen r) := by
    rcases hq_pair with hq | hq
    · exact hq
    · exfalso; apply not_isConj_q_w_g5 hr hcop
      have hqw : ψ ⟨(1, qGen r), wGen⟩ = ⟨(1, (qGen r)⁻¹), wGen⟩ := by
        rw [show (⟨(1, qGen r), wGen⟩ : G5Group r) =
            SemidirectProduct.inl (1, qGen r) * SemidirectProduct.inr wGen by ext <;> simp,
          map_mul, hq, hψw]; ext <;> simp
      exact (hqw ▸ MulAut.mem_classPreservingSubgroup_iff.mp hψ_cls ⟨(1, qGen r), wGen⟩).symm
  have hm_pair : ψ (SemidirectProduct.inl (mGen, 1)) = SemidirectProduct.inl (mGen, 1) ∨
      ψ (SemidirectProduct.inl (mGen, 1)) = SemidirectProduct.inl (mGen⁻¹, 1) := by
    obtain ⟨y, hy⟩ := eq_conj_inl_of_isConj
      (MulAut.mem_classPreservingSubgroup_iff.mp hψ_cls (SemidirectProduct.inl (mGen, 1)))
    rw [hy, g5Action_eq]; dsimp only; rw [map_one]
    rcases g5MAction_orbit y mGen with hm | hm
    · left; rw [hm]
    · right; rw [hm]
  have hψ_one : ψ = 1 := by
    rcases hψc with hc | hc
    · have hm_fix : ψ (SemidirectProduct.inl (mGen, 1)) = SemidirectProduct.inl (mGen, 1) := by
        rcases hm_pair with hm | hm
        · exact hm
        · exfalso; apply not_isConj_m_wc_g5 r
          have hmwc : ψ ⟨(mGen, 1), wGen * cGen⟩ = ⟨(mGen⁻¹, 1), wGen * cGen⟩ := by
            rw [show (⟨(mGen, 1), wGen * cGen⟩ : G5Group r) =
                SemidirectProduct.inl (mGen, 1) *
                  (SemidirectProduct.inr wGen * SemidirectProduct.inr cGen) by
                rw [← map_mul]; ext <;> simp,
              map_mul, map_mul, hm, hψw, hc, ← map_mul]; ext <;> simp
          exact (hmwc ▸ MulAut.mem_classPreservingSubgroup_iff.mp hψ_cls
            ⟨(mGen, 1), wGen * cGen⟩).symm
      apply MulEquiv.ext; intro x
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (zpowers_mGen ▸ Subgroup.mem_top x.left.1)
      obtain ⟨l, hl⟩ :=
        Subgroup.mem_zpowers_iff.mp (zpowers_qGen r ▸ Subgroup.mem_top x.left.2)
      obtain ⟨i, j, m, hrw⟩ := exists_wNormalForm x.right
      have hdecomp : x = (SemidirectProduct.inl (mGen, 1)) ^ k *
          (SemidirectProduct.inl (1, qGen r)) ^ l *
          ((SemidirectProduct.inr wGen) ^ (i : ℕ) * (SemidirectProduct.inr bGen) ^ (j : ℕ) *
            (SemidirectProduct.inr cGen) ^ (m : ℕ)) := by
        rw [← map_zpow, ← map_zpow, ← map_pow, ← map_pow, ← map_pow, ← map_mul, ← map_mul,
          ← map_mul, ← hrw]; ext <;> simp [hk, hl]
      nth_rw 1 [hdecomp]
      rw [map_mul, map_mul, map_zpow, map_zpow, map_mul, map_mul, map_pow, map_pow,
        map_pow, hm_fix, hq_fix, hψw, hψb, hc, ← hdecomp]; rfl
    · exfalso
      have hwzc : wGen * (zGen * cGen) = wGen ^ 5 * cGen := by
        rw [← mul_assoc, ← wGen_pow_four, ← pow_succ']
      have hm_inv :
          ψ (SemidirectProduct.inl (mGen, 1)) = SemidirectProduct.inl (mGen⁻¹, 1) := by
        have hmwc_conj :=
          MulAut.mem_classPreservingSubgroup_iff.mp hψ_cls ⟨(mGen, 1), wGen * cGen⟩
        rcases hm_pair with hm | hm
        · exfalso
          have hmwc : ψ ⟨(mGen, 1), wGen * cGen⟩ = ⟨(mGen, 1), wGen ^ 5 * cGen⟩ := by
            rw [show (⟨(mGen, 1), wGen * cGen⟩ : G5Group r) =
                SemidirectProduct.inl (mGen, 1) *
                  (SemidirectProduct.inr wGen * SemidirectProduct.inr cGen) by
                rw [← map_mul]; ext <;> simp,
              map_mul, map_mul, hm, hψw, hc, ← map_mul, hwzc]
            ext <;> simp [-map_mul, -map_pow]
          rw [hmwc] at hmwc_conj
          obtain ⟨⟨s, y⟩, hy⟩ := isConj_iff.mp hmwc_conj
          have hwcy : y⁻¹ * (wGen * cGen) * y = wGen ^ 5 * cGen := by
            have hrt := congrArg SemidirectProduct.right hy
            simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right] at hrt
            calc
              y⁻¹ * (wGen * cGen) * y = y⁻¹ * (y * (wGen ^ 5 * cGen) * y⁻¹) * y := by rw [hrt]
              _ = wGen ^ 5 * cGen := by group
          have hme := congrArg (fun z ↦ (toG5Hom r z).left.1)
            (conj_mElem_of_conj_wGen_mul_cGen_eq r hwcy)
          have hleft : (⟨s, y⟩ * ⟨(mGen, 1), wGen ^ 5 * cGen⟩ * ⟨s, y⟩⁻¹ : G5Group r).left.1 =
              g5MAction y mGen := by
            simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
              SemidirectProduct.inv_left, g5Action_eq, Prod.fst_mul, Prod.fst_inv]
            have hw5c : g5MAction (wGen ^ 5 * cGen) = 1 := by
              rw [map_mul, map_pow]; ext a : 1; simp [pow_succ', MulAut.mul_apply]
            have hcancel : g5MAction (y * (wGen ^ 5 * cGen)) (g5MAction y⁻¹ s.1⁻¹) = s.1⁻¹ := by
              rw [map_mul, MulAut.mul_apply, hw5c, MulAut.one_apply, ← MulAut.mul_apply,
                ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
            rw [hcancel, mul_right_comm, mul_inv_cancel, one_mul]
          have hl2 := congrArg (fun z : G5Group r ↦ z.left.1) hy
          rw [hleft] at hl2
          have hto5 : (toG5Hom r ((SemidirectProduct.inr y : VerbekenGroup r)⁻¹ * mElem r *
              SemidirectProduct.inr y)).left.1 = g5MAction y mGen := by
            rw [map_mul, map_mul, map_inv,
              show toG5Hom r (mElem r) = SemidirectProduct.inl (mGen, 1) by
                ext <;> simp [mElem_def],
              show toG5Hom r (SemidirectProduct.inr y) = SemidirectProduct.inr y by ext <;> simp]
            have hconj_m : (SemidirectProduct.inr y : G5Group r)⁻¹ *
                SemidirectProduct.inl (mGen, 1) * SemidirectProduct.inr y =
                SemidirectProduct.inl (g5Action r y (mGen, 1)) := by
              apply SemidirectProduct.ext <;> simp [g5Action_eq]
            rw [hconj_m]; simp [g5Action_eq]
          rw [hto5] at hme
          rw [show toG5Hom r (mElem r)⁻¹ = SemidirectProduct.inl (mGen⁻¹, 1) by
            ext <;> simp [mElem_def]] at hme
          exact mGen_ne_inv (hl2.symm.trans hme)
        · exact hm
      apply not_isConj_m_q_b_g5 hr hcop
      have hmqb : ψ ⟨(mGen, qGen r), bGen⟩ = ⟨(mGen⁻¹, qGen r), bGen⟩ := by
        rw [show (⟨(mGen, qGen r), bGen⟩ : G5Group r) =
            SemidirectProduct.inl (mGen, 1) * SemidirectProduct.inl (1, qGen r) *
              SemidirectProduct.inr bGen by ext <;> simp,
          map_mul, map_mul, hm_inv, hq_fix, hψb]; ext <;> simp
      exact (hmqb ▸ MulAut.mem_classPreservingSubgroup_iff.mp hψ_cls ⟨(mGen, qGen r), bGen⟩).symm
  have hinner : MulAut.conj g * φ ∈ MulAut.innerAut (G5Group r) := by
    change ψ ∈ _; rw [hψ_one]; exact one_mem _
  exact (MulAut.innerAut (G5Group r)).mul_mem_cancel_left ⟨g, rfl⟩ |>.mp hinner

end Papers.arxiv_2608_03254

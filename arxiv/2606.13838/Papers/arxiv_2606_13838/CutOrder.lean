module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Alonso, Cristóbal Rivas, "Free product
   of bi-orderable group is bi-orderable: A simple dynamical proof", arXiv:2606.13838,
   https://arxiv.org/abs/2606.13838. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13838.CutReduction
public import Papers.arxiv_2606_13838.PeriodicLifts
public import Papers.arxiv_2606_13838.PingPongAction
public import Papers.arxiv_2606_13838.PingPongGeometry
public import Papers.arxiv_2606_13838.Preliminaries

import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Cut Positive Cone and Bi-Orderings of Countable Free Products

This file formalizes the second half of Step 3 of Alonso–Rivas (`arXiv:2606.13838`, Section 3)
under standard Lean axioms: the support-infimum dichotomy (Lemma 3.10), the right-germ
characterization at `1/2` (Lemma 3.11), conjugation equivariance of `supportInf` under order
automorphisms of `ℝ`, the right-neighborhood sign dichotomy (Proposition 3.6), the bi-positive
cone `cutPositiveCone` on `A ∗ B`, and the countable bi-order extension theorem (Theorem 3.1(i)).

## Main declarations

- `Papers.arxiv_2606_13838.supportInf_mem_cutRho_orbit_half_of_evalConjList`,
  `Papers.arxiv_2606_13838.supportInf_dichotomy`: Lemma 3.10.
- `Papers.arxiv_2606_13838.exists_inr_cutRho_eqOn_Ico_of_supportInf_eq_half`: Lemma 3.11.
- `Papers.arxiv_2606_13838.supportInf_inv`,
  `Papers.arxiv_2606_13838.supportInf_conj_of_orderIso`,
  `Papers.arxiv_2606_13838.cutRho_conj`,
  `Papers.arxiv_2606_13838.supportInf_conj`: inverse and conjugation behavior of `supportInf`.
- `Papers.arxiv_2606_13838.cutRho_inl_le_of_pos_of_lt_one`,
  `Papers.arxiv_2606_13838.cutRho_inr_le_of_half_lt_of_lt_one`,
  `Papers.arxiv_2606_13838.exists_right_nhd_cutRho_sign`: Proposition 3.6.
- `Papers.arxiv_2606_13838.cutPositiveCone`,
  `Papers.arxiv_2606_13838.cutPositiveCone_conj_invariant_of_orderIso`,
  `Papers.arxiv_2606_13838.isBiPositiveCone_cutPositiveCone`,
  `Papers.arxiv_2606_13838.cutPositiveCone_inl_iff`,
  `Papers.arxiv_2606_13838.cutPositiveCone_inr_iff`,
  `Papers.arxiv_2606_13838.cutBiOrder`,
  `Papers.arxiv_2606_13838.exists_biOrder_coprod_extending_of_countable`: positive cone,
  induced bi-order on `A ∗ B`, and Theorem 3.1(i).

## Source correspondence

Corresponds to `Biorders_V6.tex`,
Section 3, Step 3 (lines 570–703):
- Lemma 3.10 (`\label{lema soporte}`, lines 657–678):
  `supportInf_mem_cutRho_orbit_half_of_evalConjList`, `supportInf_dichotomy`.
- Lemma 3.11 (`\label{lema germen}`, lines 692–696):
  `exists_inr_cutRho_eqOn_Ico_of_supportInf_eq_half`.
- Proposition 3.6 (`\label{prop principal}`, lines 571–574, 700–702):
  `cutRho_inl_le_of_pos_of_lt_one`, `cutRho_inr_le_of_half_lt_of_lt_one`,
  `exists_right_nhd_cutRho_sign`.
- Theorem 3.1(i) (`\label{teo main 2}`, lines 432–439, 580–583):
  `cutPositiveCone`, `cutPositiveCone_conj_invariant_of_orderIso`,
  `isBiPositiveCone_cutPositiveCone`, `cutPositiveCone_inl_iff`, `cutPositiveCone_inr_iff`,
  `cutBiOrder`, `exists_biOrder_coprod_extending_of_countable`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_13838

open Function
open scoped Monoid.Coprod Topology

/-! ### Lemma 3.10: support infimum dichotomy -/

section SupportDichotomy

variable {A B : Type*} [Group A] [Countable A] [LinearOrder A] [MulLeftStrictMono A]
  [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B]

/-- **Lemma 3.10`, pure-conjugate case**: for any nontrivial product
`evalConjList cs`, its support infimum belongs to the `cutRho A B`-orbit of `1 / 2`. -/
theorem supportInf_mem_cutRho_orbit_half_of_evalConjList {cs : List (A × B)}
    (hw : evalConjList cs ≠ 1) :
    ∃ v : A ∗ B, supportInf (evalConjList cs) = cutRho A B v (1 / 2) := by
  let x : ℝ := supportInf (evalConjList cs)
  have hred_x_ne : redWord cs x ≠ 1 := by
    obtain ⟨δ, hδ, hIco, -⟩ := lem_reduction (A := A) (B := B) cs x
    obtain ⟨y, hy_Ioo, hy_ne⟩ := exists_cutRho_ne_in_Ioo_right hw hδ
    have hy_eq : cutRho A B (evalConjList cs) y = cutRho A B (redWord cs x) y :=
      (hIco y ⟨hy_Ioo.1.le, hy_Ioo.2⟩).2.2
    intro h1
    apply hy_ne
    rw [hy_eq, h1, map_one, RelIso.one_apply]
  have hred_lt : ∀ y : ℝ, y < x → redWord cs y = 1 := by
    intro y hyx
    by_contra hy_ne
    obtain ⟨δ, hδ, hIco, hge⟩ := lem_reduction (A := A) (B := B) cs y
    have hyv : y < min (y + δ) x := lt_min (by linarith) hyx
    obtain ⟨z, hz_Ioo, hz_ne⟩ := exists_widetildeRho_ne_on_Ioo hy_ne hyv
    have hz_Ico : z ∈ Set.Ico y (y + δ) :=
      ⟨hz_Ioo.1.le, hz_Ioo.2.trans_le (min_le_left _ _)⟩
    have hz_lt_x : z < x := hz_Ioo.2.trans_le (min_le_right _ _)
    have hz_eval : cutRho A B (evalConjList cs) z = z := cutRho_eq_self_of_lt_supportInf hz_lt_x
    have hz_red : cutRho A B (evalConjList cs) z = cutRho A B (redWord cs y) z :=
      (hIco z hz_Ico).2.2
    have hz_wide : cutRho A B (redWord cs y) z = widetildeRho A B (redWord cs y) z :=
      hge z hz_Ioo.1.le
    exact hz_ne (hz_wide.symm.trans (hz_red.symm.trans hz_eval))
  have hjump : ∀ y : ℝ, y < x → redWord cs y ≠ redWord cs x := fun y hyx heq ↦
    hred_x_ne (heq.symm.trans (hred_lt y hyx))
  obtain ⟨i, hi⟩ := exists_trajPoint_eq_cutRhoA_half_of_redWord_jump cs x hjump
  rw [trajPoint_apply, ← cutRho_inl (A := A) (B := B)] at hi
  refine ⟨(evalConjList (cs.take i.1))⁻¹ * Monoid.Coprod.inl (cs[i]).1, ?_⟩
  rw [map_mul, map_inv, RelIso.mul_apply]
  change x = (cutRho A B (evalConjList (cs.take i.1))).symm
    (cutRho A B (Monoid.Coprod.inl (cs[i]).1) (1 / 2))
  rw [← hi, OrderIso.symm_apply_apply]

/-- **Lemma 3.10**: for any nontrivial `inl a₀ * evalConjList cs`, if
`a₀ ≠ 1` then `supportInf = 0`, and if `a₀ = 1` then `supportInf` lies in the `cutRho A B`-orbit
of `1 / 2`. -/
theorem supportInf_dichotomy {a₀ : A} {cs : List (A × B)}
    (hw : Monoid.Coprod.inl a₀ * evalConjList cs ≠ 1) :
    (a₀ ≠ 1 → supportInf (Monoid.Coprod.inl a₀ * evalConjList cs) = 0) ∧
      (a₀ = 1 → ∃ v : A ∗ B, supportInf (Monoid.Coprod.inl a₀ * evalConjList cs) =
        cutRho A B v (1 / 2)) := by
  refine ⟨fun ha₀ ↦ supportInf_inl_mul_evalConjList_eq_zero ha₀ cs, fun ha₀ ↦ ?_⟩
  subst ha₀
  simp only [map_one, one_mul] at hw ⊢
  exact supportInf_mem_cutRho_orbit_half_of_evalConjList hw

end SupportDichotomy

/-! ### Lemma 3.11: right germ at `1 / 2` -/

section RightGerm

variable {A B : Type*} [Group A] [Countable A] [LinearOrder A] [MulLeftStrictMono A]
  [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B]

/-- **Lemma 3.11**: if `supportInf w = 1 / 2`, then on some right
neighborhood `[1 / 2, 1 / 2 + δ)`, `cutRho A B w` agrees with `cutRho A B (Monoid.Coprod.inr b)`
for some `b ≠ 1` in `B`. -/
theorem exists_inr_cutRho_eqOn_Ico_of_supportInf_eq_half {w : A ∗ B}
    (hxw : supportInf w = 1 / 2) :
    ∃ b : B, b ≠ 1 ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ Set.Ico (1 / 2 : ℝ) (1 / 2 + δ),
        cutRho A B w x = cutRho A B (Monoid.Coprod.inr b) x := by
  have hw1 : w ≠ 1 := by
    intro h1
    rw [h1, supportInf_one] at hxw
    norm_num at hxw
  obtain ⟨a₀, cs, rfl⟩ := exists_inl_mul_evalConjList w
  have ha₀ : a₀ = 1 := by
    by_contra hne
    rw [supportInf_inl_mul_evalConjList_eq_zero hne cs] at hxw
    norm_num at hxw
  subst ha₀
  simp only [map_one, one_mul] at hw1 hxw ⊢
  let w' : A ∗ B := redWord cs (1 / 2)
  obtain ⟨δ, hδ, hIco, hge⟩ := lem_reduction (A := A) (B := B) cs (1 / 2)
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Ico (1 / 2 : ℝ) (1 / 2 + δ) :=
    ⟨le_rfl, lt_add_of_pos_right (1 / 2 : ℝ) hδ⟩
  have hfix : widetildeRho A B w' (1 / 2) = 1 / 2 := by
    have hcut_half : cutRho A B (evalConjList cs) (1 / 2) = 1 / 2 := by
      simpa [hxw] using cutRho_supportInf (evalConjList cs)
    rw [← hge (1 / 2) le_rfl, ← (hIco (1 / 2) hhalf_mem).2.2, hcut_half]
  obtain ⟨b, hb_eq⟩ := (widetildeRho_apply_one_half_eq_iff w').mp hfix
  have hb1 : b ≠ 1 := by
    intro hb
    have hw'1 : w' = 1 := by rw [← hb_eq, hb, map_one]
    obtain ⟨y, hy_Ioo, hy_ne⟩ := exists_cutRho_ne_in_Ioo_right hw1 hδ
    rw [hxw] at hy_Ioo
    have hy_eq : cutRho A B (evalConjList cs) y = cutRho A B w' y :=
      (hIco y ⟨hy_Ioo.1.le, hy_Ioo.2⟩).2.2
    rw [hw'1, map_one, RelIso.one_apply] at hy_eq
    exact hy_ne hy_eq
  refine ⟨b, hb1, δ, hδ, fun x hx ↦ ?_⟩
  rw [(hIco x hx).2.2, hb_eq]

end RightGerm

/-! ### General conjugation and inverse behavior of `supportInf` -/

section SupportConjugation

variable {A B : Type*} [Group A] [Countable A] [LinearOrder A] [MulLeftStrictMono A]
  [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B]

/-- Taking inverses preserves the support infimum: `supportInf w⁻¹ = supportInf w`. -/
theorem supportInf_inv (w : A ∗ B) : supportInf w⁻¹ = supportInf w := by
  have hset : {x : ℝ | cutRho A B w⁻¹ x ≠ x} = {x : ℝ | cutRho A B w x ≠ x} := by
    ext x
    rw [map_inv]
    change (cutRho A B w).symm x ≠ x ↔ cutRho A B w x ≠ x
    exact not_congr ⟨fun h ↦ by conv_lhs => rw [← h]; exact (cutRho A B w).apply_symm_apply x,
      fun h ↦ (cutRho A B w).symm_apply_eq.mpr h.symm⟩
  rw [supportInf_def, supportInf_def, hset]

/-- **Conjugation equivariance of `supportInf`**: for any group automorphism `φ : A ∗ B ≃* A ∗ B`
and order automorphism `h : ℝ ≃o ℝ` conjugating `cutRho A B` to `cutRho A B ∘ φ`, we have
`supportInf (φ w) = h (supportInf w)` for every nontrivial `w ≠ 1`. -/
theorem supportInf_conj_of_orderIso {φ : A ∗ B ≃* A ∗ B} {h : ℝ ≃o ℝ}
    (hconj : ∀ (w : A ∗ B) (x : ℝ), h (cutRho A B w (h.symm x)) = cutRho A B (φ w) x)
    {w : A ∗ B} (hw : w ≠ 1) :
    supportInf (φ w) = h (supportInf w) := by
  let S : Set ℝ := {x : ℝ | cutRho A B w x ≠ x}
  let T : Set ℝ := {y : ℝ | cutRho A B (φ w) y ≠ y}
  have hconj_fwd : ∀ x : ℝ, cutRho A B (φ w) (h x) = h (cutRho A B w x) := fun x ↦ by
    simpa [OrderIso.symm_apply_apply] using (hconj w (h x)).symm
  have hS_ne : S.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    apply hw
    apply cutRho_injective (A := A) (B := B)
    rw [map_one]
    refine DFunLike.ext _ _ fun x ↦ by_contra fun hx_ne ↦ ?_
    have hx_mem : x ∈ S := hx_ne
    rw [hempty] at hx_mem
    exact hx_mem
  have hS_bdd : BddBelow S :=
    ⟨0, fun x hx ↦ not_lt.mp fun hlt ↦ hx (cutRho_apply_nonpos w hlt.le)⟩
  have hxS_iff : ∀ x : ℝ, x ∈ S → h x ∈ T := fun x hx heq ↦
    hx (h.injective (by rw [← hconj_fwd x, heq]))
  have hyT_iff : ∀ y : ℝ, y ∈ T → h.symm y ∈ S := fun y hy heq ↦
    hy (by rw [← hconj w y, heq, OrderIso.apply_symm_apply])
  have hT_ne : T.Nonempty := by
    obtain ⟨x, hx⟩ := hS_ne
    exact ⟨h x, hxS_iff x hx⟩
  have hT_bdd : BddBelow T :=
    ⟨h (sInf S), fun y hy ↦ (h.monotone (csInf_le hS_bdd (hyT_iff y hy))).trans_eq
      (h.apply_symm_apply y)⟩
  have hle : h (sInf S) ≤ sInf T :=
    le_csInf hT_ne fun y hy ↦ (h.monotone (csInf_le hS_bdd (hyT_iff y hy))).trans_eq
      (h.apply_symm_apply y)
  have hge : sInf T ≤ h (sInf S) := by
    have hsInf_le : h.symm (sInf T) ≤ sInf S :=
      le_csInf hS_ne fun x hx ↦
        (h.symm.monotone (csInf_le hT_bdd (hxS_iff x hx))).trans_eq (h.symm_apply_apply x)
    calc
      sInf T = h (h.symm (sInf T)) := (h.apply_symm_apply (sInf T)).symm
      _ ≤ h (sInf S) := h.monotone hsInf_le
  rw [supportInf_def, supportInf_def]
  exact le_antisymm hge hle

/-- Inner conjugation identity for `cutRho A B`. -/
theorem cutRho_conj (g w : A ∗ B) (x : ℝ) :
    cutRho A B g (cutRho A B w ((cutRho A B g).symm x)) = cutRho A B (g * w * g⁻¹) x := by
  rw [map_mul, map_mul, map_inv, RelIso.mul_apply, RelIso.mul_apply]
  rfl

/-- Inner conjugation equivariance of `supportInf`: for every `g : A ∗ B` and `w ≠ 1`,
`supportInf (g * w * g⁻¹) = cutRho A B g (supportInf w)`. -/
theorem supportInf_conj (g : A ∗ B) {w : A ∗ B} (hw : w ≠ 1) :
    supportInf (g * w * g⁻¹) = cutRho A B g (supportInf w) :=
  supportInf_conj_of_orderIso (φ := MulAut.conj g) (h := cutRho A B g) (cutRho_conj g) hw

end SupportConjugation

/-! ### Proposition 3.6: right-neighborhood sign dichotomy -/

section Proposition36

variable {A B : Type*} [Group A] [Countable A] [LinearOrder A] [MulLeftStrictMono A]
  [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B]

/-- Negative factor sign property for `A` (Remark 3.7): if `a < 1`, then
`cutRho A B (Monoid.Coprod.inl a) x ≤ x` for all `x > 0`. -/
theorem cutRho_inl_le_of_pos_of_lt_one [MulRightStrictMono A] {a : A} (ha : a < 1)
    (x : ℝ) (hx : 0 < x) :
    cutRho A B (Monoid.Coprod.inl a) x ≤ x := by
  have hx' : 0 < cutRho A B (Monoid.Coprod.inl a) x := (cutRho_pos_iff _ _).mpr hx
  have hainv : 1 < a⁻¹ := by simpa using mul_lt_mul_right ha a⁻¹
  have hle := (one_lt_iff_le_cutRho_inl_of_pos (B := B) (inv_ne_one.mpr ha.ne)).mp hainv
    (cutRho A B (Monoid.Coprod.inl a) x) hx'
  rwa [← RelIso.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one,
    RelIso.one_apply] at hle

/-- Negative factor sign property for `B` (Remark 3.7): if `b < 1`, then
`cutRho A B (Monoid.Coprod.inr b) x ≤ x` for all `x > 1 / 2`. -/
theorem cutRho_inr_le_of_half_lt_of_lt_one [MulRightStrictMono B] {b : B} (hb : b < 1)
    (x : ℝ) (hx : 1 / 2 < x) :
    cutRho A B (Monoid.Coprod.inr b) x ≤ x := by
  have hx' : 1 / 2 < cutRho A B (Monoid.Coprod.inr b) x := by
    rw [cutRho_inr]
    exact (cutRhoB_gt_half_iff b x).mpr hx
  have hbinv : 1 < b⁻¹ := by simpa using mul_lt_mul_right hb b⁻¹
  have hle := (one_lt_iff_le_cutRho_inr_of_half_lt (A := A) (inv_ne_one.mpr hb.ne)).mp hbinv
    (cutRho A B (Monoid.Coprod.inr b) x) hx'
  rwa [← RelIso.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one,
    RelIso.one_apply] at hle

/-- **Proposition 3.6**: for any nontrivial `w : A ∗ B`, there exists
`δ > 0` such that `cutRho A B w` acts nontrivially on `(supportInf w, supportInf w + δ)` and has
a well-defined sign (`x ≤ cutRho A B w x` everywhere or `cutRho A B w x ≤ x` everywhere) on
`[supportInf w, supportInf w + δ)`. -/
theorem exists_right_nhd_cutRho_sign [MulRightStrictMono A] [MulRightStrictMono B]
    {w : A ∗ B} (hw : w ≠ 1) :
    ∃ δ : ℝ, 0 < δ ∧
      (∃ x ∈ Set.Ioo (supportInf w) (supportInf w + δ), cutRho A B w x ≠ x) ∧
      ((∀ x ∈ Set.Ico (supportInf w) (supportInf w + δ), x ≤ cutRho A B w x) ∨
        (∀ x ∈ Set.Ico (supportInf w) (supportInf w + δ), cutRho A B w x ≤ x)) := by
  obtain ⟨a₀, cs, hw_eq⟩ := exists_inl_mul_evalConjList w
  subst hw_eq
  by_cases ha₀ : a₀ = 1
  · subst ha₀
    simp only [map_one, one_mul] at hw ⊢
    obtain ⟨v, hv⟩ := supportInf_mem_cutRho_orbit_half_of_evalConjList hw
    let u : A ∗ B := v⁻¹ * evalConjList cs * v
    have hu1 : u ≠ 1 := by
      intro h1
      apply hw
      calc
        evalConjList cs = v * u * v⁻¹ := by dsimp [u]; group
        _ = 1 := by rw [h1]; group
    have hw_conj : v * u * v⁻¹ = evalConjList cs := by dsimp [u]; group
    have hxw_conj : supportInf (evalConjList cs) = cutRho A B v (supportInf u) := by
      rw [← hw_conj]
      exact supportInf_conj v hu1
    have hxu : supportInf u = 1 / 2 := (cutRho A B v).injective (hxw_conj.symm.trans hv)
    obtain ⟨b, hb, δ₁, hδ₁, hgerm⟩ :=
      exists_inr_cutRho_eqOn_Ico_of_supportInf_eq_half hxu
    let h : ℝ ≃o ℝ := cutRho A B v
    let δ : ℝ := h (1 / 2 + δ₁) - h (1 / 2)
    have hδ : 0 < δ := sub_pos.mpr (h.strictMono (lt_add_of_pos_right (1 / 2 : ℝ) hδ₁))
    have h_end : supportInf (evalConjList cs) + δ = h (1 / 2 + δ₁) := by
      dsimp [δ, h]
      rw [hv]
      ring
    refine ⟨δ, hδ, exists_cutRho_ne_in_Ioo_right hw hδ, ?_⟩
    have htransport : ∀ {x : ℝ}, x ∈ Set.Ico (supportInf (evalConjList cs))
        (supportInf (evalConjList cs) + δ) → h.symm x ∈ Set.Ico (1 / 2 : ℝ) (1 / 2 + δ₁) := by
      intro x hx
      rw [h_end, hv] at hx
      exact ⟨(h.symm_apply_apply (1 / 2)).symm.le.trans (h.symm.monotone hx.1),
        (h.symm.strictMono hx.2).trans_eq (h.symm_apply_apply (1 / 2 + δ₁))⟩
    rcases lt_or_gt_of_ne hb with hb_lt | hb_gt
    · refine Or.inr fun x hx ↦ ?_
      have hy_mem := htransport hx
      have hy_le : cutRho A B u (h.symm x) ≤ h.symm x := by
        rw [hgerm (h.symm x) hy_mem]
        rcases eq_or_lt_of_le hy_mem.1 with heq | hlt
        · rw [← heq, cutRho_inr, cutRhoB_apply_one_half]
        · exact cutRho_inr_le_of_half_lt_of_lt_one hb_lt (h.symm x) hlt
      calc
        cutRho A B (evalConjList cs) x = cutRho A B (v * u * v⁻¹) x := by rw [hw_conj]
        _ = h (cutRho A B u (h.symm x)) := (cutRho_conj v u x).symm
        _ ≤ h (h.symm x) := h.monotone hy_le
        _ = x := h.apply_symm_apply x
    · refine Or.inl fun x hx ↦ ?_
      have hy_mem := htransport hx
      have hle_y : h.symm x ≤ cutRho A B u (h.symm x) := by
        rw [hgerm (h.symm x) hy_mem]
        rcases eq_or_lt_of_le hy_mem.1 with heq | hlt
        · rw [← heq, cutRho_inr, cutRhoB_apply_one_half]
        · exact (one_lt_iff_le_cutRho_inr_of_half_lt (A := A) hb).mp hb_gt (h.symm x) hlt
      calc
        x = h (h.symm x) := (h.apply_symm_apply x).symm
        _ ≤ h (cutRho A B u (h.symm x)) := h.monotone hle_y
        _ = cutRho A B (v * u * v⁻¹) x := cutRho_conj v u x
        _ = cutRho A B (evalConjList cs) x := by rw [hw_conj]
  · have hxw : supportInf (Monoid.Coprod.inl a₀ * evalConjList cs) = 0 :=
      supportInf_inl_mul_evalConjList_eq_zero ha₀ cs
    obtain ⟨δ, hδ, hnear⟩ := cutRho_inl_mul_evalConjList_eq_near_zero (B := B) a₀ cs
    refine ⟨δ, hδ, exists_cutRho_ne_in_Ioo_right hw hδ, ?_⟩
    rcases lt_or_gt_of_ne ha₀ with ha_lt | ha_gt
    · refine Or.inr fun x hx ↦ ?_
      rw [hxw, zero_add] at hx
      rw [hnear x hx.2.le]
      rcases eq_or_lt_of_le hx.1 with rfl | hpos
      · simp
      · exact cutRho_inl_le_of_pos_of_lt_one ha_lt x hpos
    · refine Or.inl fun x hx ↦ ?_
      rw [hxw, zero_add] at hx
      rw [hnear x hx.2.le]
      rcases eq_or_lt_of_le hx.1 with rfl | hpos
      · simp
      · exact (one_lt_iff_le_cutRho_inl_of_pos (B := B) ha₀).mp ha_gt x hpos

end Proposition36

/-! ### Positive cone `cutPositiveCone` and Theorem 3.1(i) -/

section PositiveCone

/-- The bi-positive cone on `A ∗ B` induced by `cutRho A B`: nontrivial elements `w` moving
points to the right (weakly) on some right-neighborhood `[supportInf w, supportInf w + δ)`. -/
noncomputable def cutPositiveCone (A B : Type*) [Group A] [Countable A] [LinearOrder A]
    [MulLeftStrictMono A] [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B] :
    Set (A ∗ B) :=
  {w : A ∗ B | w ≠ 1 ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ x ∈ Set.Ico (supportInf w) (supportInf w + δ), x ≤ cutRho A B w x}

/-- Definitional unfolding of `cutPositiveCone`. -/
theorem cutPositiveCone_def (A B : Type*) [Group A] [Countable A] [LinearOrder A]
    [MulLeftStrictMono A] [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B] :
    cutPositiveCone A B = {w : A ∗ B | w ≠ 1 ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ Set.Ico (supportInf w) (supportInf w + δ), x ≤ cutRho A B w x} := by
  rfl

section ConeProperties

variable {A B : Type*} [Group A] [Countable A] [LinearOrder A] [MulLeftStrictMono A]
  [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B]

/-- Membership characterization for `cutPositiveCone A B`. -/
@[simp, grind =]
theorem mem_cutPositiveCone_iff {w : A ∗ B} :
    w ∈ cutPositiveCone A B ↔ w ≠ 1 ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ Set.Ico (supportInf w) (supportInf w + δ), x ≤ cutRho A B w x :=
  Iff.rfl

/-- If `cutRho A B w x ≤ x` on some right-neighborhood `[supportInf w, supportInf w + δ)`, then
`w ∉ cutPositiveCone A B`. -/
theorem notMem_cutPositiveCone_of_Ico_le {w : A ∗ B} {δ : ℝ} (hδ : 0 < δ)
    (hle : ∀ x ∈ Set.Ico (supportInf w) (supportInf w + δ), cutRho A B w x ≤ x) :
    w ∉ cutPositiveCone A B := by
  rintro ⟨hw1, δ', hδ', hge⟩
  obtain ⟨x, hx_Ioo, hx_ne⟩ := exists_cutRho_ne_in_Ioo_right hw1 (lt_min hδ hδ')
  have hx1 : x ∈ Set.Ico (supportInf w) (supportInf w + δ) :=
    ⟨hx_Ioo.1.le, hx_Ioo.2.trans_le (add_le_add_right (min_le_left _ _) _)⟩
  have hx2 : x ∈ Set.Ico (supportInf w) (supportInf w + δ') :=
    ⟨hx_Ioo.1.le, hx_Ioo.2.trans_le (add_le_add_right (min_le_right _ _) _)⟩
  exact hx_ne (le_antisymm (hle x hx1) (hge x hx2))

/-- If `w ≠ 1` and `cutRho A B w x ≤ x` on `[supportInf w, supportInf w + δ)`, then
`w⁻¹ ∈ cutPositiveCone A B`. -/
theorem mem_cutPositiveCone_of_inv_Ico_le {w : A ∗ B} (hw : w ≠ 1) {δ : ℝ} (hδ : 0 < δ)
    (hle : ∀ x ∈ Set.Ico (supportInf w) (supportInf w + δ), cutRho A B w x ≤ x) :
    w⁻¹ ∈ cutPositiveCone A B := by
  let f : ℝ ≃o ℝ := cutRho A B w
  have hfsymm_fix : f.symm (supportInf w) = supportInf w :=
    f.symm_apply_eq.mpr (cutRho_supportInf w).symm
  obtain ⟨δ', hδ', hball⟩ :=
    Metric.continuousAt_iff.mp f.symm.continuous.continuousAt δ hδ
  refine ⟨inv_ne_one.mpr hw, δ', hδ', fun x hx ↦ ?_⟩
  rw [supportInf_inv] at hx
  have hy_ge : supportInf w ≤ f.symm x := hfsymm_fix ▸ f.symm.monotone hx.1
  have hdist_x : dist x (supportInf w) < δ' := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
    linarith [hx.2]
  have hdist_y : dist (f.symm x) (supportInf w) < δ := by
    simpa [hfsymm_fix] using hball hdist_x
  have hy_lt : f.symm x < supportInf w + δ := by
    rw [Real.dist_eq, abs_lt] at hdist_y
    linarith [hdist_y.2]
  have hfy : f (f.symm x) ≤ f.symm x := hle (f.symm x) ⟨hy_ge, hy_lt⟩
  rw [f.apply_symm_apply] at hfy
  rw [map_inv]
  exact hfy

private lemma mem_cutPositiveCone_map_of_orderIso {φ : A ∗ B ≃* A ∗ B} {h : ℝ ≃o ℝ}
    (hconj : ∀ (w : A ∗ B) (x : ℝ), h (cutRho A B w (h.symm x)) = cutRho A B (φ w) x)
    {w : A ∗ B} (hw : w ∈ cutPositiveCone A B) :
    φ w ∈ cutPositiveCone A B := by
  obtain ⟨hw1, δ, hδ, hge⟩ := hw
  have hne1 : φ w ≠ 1 := fun h1 ↦ hw1 (φ.map_eq_one_iff.mp h1)
  have hsup : supportInf (φ w) = h (supportInf w) := supportInf_conj_of_orderIso hconj hw1
  let δ' : ℝ := h (supportInf w + δ) - h (supportInf w)
  have hδ' : 0 < δ' := sub_pos.mpr (h.strictMono (lt_add_of_pos_right (supportInf w) hδ))
  refine ⟨hne1, δ', hδ', fun x hx ↦ ?_⟩
  have h_end : supportInf (φ w) + δ' = h (supportInf w + δ) := by
    dsimp [δ']
    rw [hsup]
    ring
  rw [h_end, hsup] at hx
  have hy_mem : h.symm x ∈ Set.Ico (supportInf w) (supportInf w + δ) :=
    ⟨by simpa using h.symm.monotone hx.1, by simpa using h.symm.strictMono hx.2⟩
  calc
    x = h (h.symm x) := (h.apply_symm_apply x).symm
    _ ≤ h (cutRho A B w (h.symm x)) := h.monotone (hge (h.symm x) hy_mem)
    _ = cutRho A B (φ w) x := hconj w x

/-- **Topological-conjugacy invariance of `cutPositiveCone`**: any group automorphism
`φ : A ∗ B ≃* A ∗ B` whose `cutRho A B`-action is conjugated by an order automorphism
`h : ℝ ≃o ℝ` preserves membership in `cutPositiveCone A B`. -/
theorem cutPositiveCone_conj_invariant_of_orderIso {φ : A ∗ B ≃* A ∗ B} {h : ℝ ≃o ℝ}
    (hconj : ∀ (w : A ∗ B) (x : ℝ), h (cutRho A B w (h.symm x)) = cutRho A B (φ w) x)
    (w : A ∗ B) :
    φ w ∈ cutPositiveCone A B ↔ w ∈ cutPositiveCone A B := by
  refine ⟨fun hφw ↦ ?_, mem_cutPositiveCone_map_of_orderIso hconj⟩
  have hconj_symm : ∀ (u : A ∗ B) (y : ℝ),
      h.symm (cutRho A B u (h.symm.symm y)) = cutRho A B (φ.symm u) y := by
    intro u y
    have hu := hconj (φ.symm u) (h y)
    simp only [MulEquiv.apply_symm_apply, OrderIso.symm_apply_apply] at hu
    change h.symm (cutRho A B u (h y)) = cutRho A B (φ.symm u) y
    rw [← hu, OrderIso.symm_apply_apply]
  simpa using mem_cutPositiveCone_map_of_orderIso hconj_symm hφw

private lemma cutPositiveCone_mul_mem {w₁ w₂ : A ∗ B} (hw₁ : w₁ ∈ cutPositiveCone A B)
    (hw₂ : w₂ ∈ cutPositiveCone A B) :
    w₁ * w₂ ∈ cutPositiveCone A B := by
  obtain ⟨hw₁1, δ₁, hδ₁, hge₁⟩ := hw₁
  obtain ⟨hw₂1, δ₂, hδ₂, hge₂⟩ := hw₂
  let x₀ : ℝ := min (supportInf w₁) (supportInf w₂)
  let f₁ : ℝ ≃o ℝ := cutRho A B w₁
  let f₂ : ℝ ≃o ℝ := cutRho A B w₂
  have hx₀_le₁ : x₀ ≤ supportInf w₁ := min_le_left _ _
  have hx₀_le₂ : x₀ ≤ supportInf w₂ := min_le_right _ _
  have hf₂_x₀ : f₂ x₀ = x₀ := cutRho_eq_self_of_le_supportInf hx₀_le₂
  have hε₀ : 0 < supportInf w₁ + δ₁ - x₀ := by linarith
  obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.mp f₂.continuous.continuousAt
    (supportInf w₁ + δ₁ - x₀) hε₀
  let δ : ℝ := min δ₂ η
  have hδ : 0 < δ := lt_min hδ₂ hη
  have hge_Ico : ∀ x ∈ Set.Ico x₀ (x₀ + δ), x ≤ f₂ x ∧ f₂ x ≤ f₁ (f₂ x) := by
    intro x hx
    have hx_lt₂ : x < supportInf w₂ + δ₂ :=
      hx.2.trans_le (add_le_add hx₀_le₂ (min_le_left _ _))
    have hle_f₂ : x ≤ f₂ x := by
      rcases le_or_gt x (supportInf w₂) with hle | hgt
      · exact (cutRho_eq_self_of_le_supportInf hle).ge
      · exact hge₂ x ⟨hgt.le, hx_lt₂⟩
    have hf₂_lt : f₂ x < supportInf w₁ + δ₁ := by
      have hdist : dist x x₀ < η := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
        linarith [hx.2, min_le_right δ₂ η]
      have hdist_f : dist (f₂ x) x₀ < supportInf w₁ + δ₁ - x₀ := by
        simpa [hf₂_x₀] using hball hdist
      rw [Real.dist_eq, abs_lt] at hdist_f
      linarith [hdist_f.2]
    have hle_f₁ : f₂ x ≤ f₁ (f₂ x) := by
      rcases le_or_gt (f₂ x) (supportInf w₁) with hle | hgt
      · exact (cutRho_eq_self_of_le_supportInf hle).ge
      · exact hge₁ (f₂ x) ⟨hgt.le, hf₂_lt⟩
    exact ⟨hle_f₂, hle_f₁⟩
  have hmoved : ∀ ε : ℝ, 0 < ε → ∃ x ∈ Set.Ioo x₀ (x₀ + min δ ε),
      cutRho A B (w₁ * w₂) x ≠ x := by
    intro ε hε
    rcases le_total (supportInf w₂) (supportInf w₁) with h21 | h12
    · have hx₀_eq : x₀ = supportInf w₂ := min_eq_right h21
      obtain ⟨x, hx_Ioo, hx_ne⟩ := exists_cutRho_ne_in_Ioo_right hw₂1 (lt_min hδ hε)
      rw [← hx₀_eq] at hx_Ioo
      have hx_Ico : x ∈ Set.Ico x₀ (x₀ + δ) :=
        ⟨hx_Ioo.1.le, hx_Ioo.2.trans_le (add_le_add_right (min_le_left _ _) _)⟩
      obtain ⟨hle₂, hle₁⟩ := hge_Ico x hx_Ico
      refine ⟨x, hx_Ioo, fun heq ↦ hx_ne ?_⟩
      rw [map_mul, RelIso.mul_apply] at heq
      exact le_antisymm (hle₁.trans heq.le) hle₂
    · have hx₀_eq : x₀ = supportInf w₁ := min_eq_left h12
      obtain ⟨x, hx_Ioo, hx_ne⟩ := exists_cutRho_ne_in_Ioo_right hw₁1 (lt_min hδ hε)
      rw [← hx₀_eq] at hx_Ioo
      have hx_Ico : x ∈ Set.Ico x₀ (x₀ + δ) :=
        ⟨hx_Ioo.1.le, hx_Ioo.2.trans_le (add_le_add_right (min_le_left _ _) _)⟩
      obtain ⟨hle₂, hle₁⟩ := hge_Ico x hx_Ico
      refine ⟨x, hx_Ioo, fun heq ↦ hx_ne ?_⟩
      rw [map_mul, RelIso.mul_apply] at heq
      have hf₂_eq : f₂ x = x := le_antisymm (hle₁.trans heq.le) hle₂
      change f₁ (f₂ x) = x at heq
      rwa [hf₂_eq] at heq
  have hmul_ne : w₁ * w₂ ≠ 1 := by
    obtain ⟨x, _, hx_ne⟩ := hmoved 1 zero_lt_one
    intro h1
    apply hx_ne
    rw [h1, map_one, RelIso.one_apply]
  have hsup_ge : x₀ ≤ supportInf (w₁ * w₂) := by
    rw [supportInf_def]
    refine le_csInf ?_ fun y hy ↦ ?_
    · obtain ⟨x, _, hx_ne⟩ := hmoved 1 zero_lt_one
      exact ⟨x, hx_ne⟩
    · by_contra! hlt
      apply hy
      rw [map_mul, RelIso.mul_apply, cutRho_eq_self_of_lt_supportInf (hlt.trans_le hx₀_le₂),
        cutRho_eq_self_of_lt_supportInf (hlt.trans_le hx₀_le₁)]
  have hsup_eq : supportInf (w₁ * w₂) = x₀ := by
    refine le_antisymm ?_ hsup_ge
    by_contra! hgt
    obtain ⟨x, hx_Ioo, hx_ne⟩ := hmoved (supportInf (w₁ * w₂) - x₀) (sub_pos.mpr hgt)
    have hx_lt : x < supportInf (w₁ * w₂) :=
      hx_Ioo.2.trans_le (by linarith [min_le_right δ (supportInf (w₁ * w₂) - x₀)])
    exact hx_ne (cutRho_eq_self_of_lt_supportInf hx_lt)
  refine ⟨hmul_ne, δ, hδ, fun x hx ↦ ?_⟩
  rw [hsup_eq] at hx
  obtain ⟨hle₂, hle₁⟩ := hge_Ico x hx
  rw [map_mul, RelIso.mul_apply]
  exact hle₂.trans hle₁

end ConeProperties

section MainOrder

variable {A B : Type*} [Group A] [Countable A] [LinearOrder A] [MulLeftStrictMono A]
  [MulRightStrictMono A] [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B]
  [MulRightStrictMono B]

/-- **Theorem 3.1(i), positive cone**: `cutPositiveCone A B` is a total bi-positive cone on
`A ∗ B`. -/
theorem isBiPositiveCone_cutPositiveCone :
    Group.IsBiPositiveCone (cutPositiveCone A B) := by
  refine Group.isBiPositiveCone_iff.mpr ⟨Group.isLeftPositiveCone_iff.mpr
    ⟨fun _ _ ↦ cutPositiveCone_mul_mem, fun h1 ↦ h1.1 rfl, fun w ↦ ?_⟩,
    fun g w hw ↦ (cutPositiveCone_conj_invariant_of_orderIso (φ := MulAut.conj g)
      (h := cutRho A B g) (cutRho_conj g) w).mpr hw⟩
  by_cases hw1 : w = 1
  · exact Or.inl hw1
  · obtain ⟨δ, hδ, -, hpos | hneg⟩ := exists_right_nhd_cutRho_sign hw1
    · exact Or.inr (Or.inl ⟨hw1, δ, hδ, hpos⟩)
    · exact Or.inr (Or.inr (mem_cutPositiveCone_of_inv_Ico_le hw1 hδ hneg))

end MainOrder

section FactorExtensions

variable {A B : Type*} [Group A] [Countable A] [LinearOrder A] [MulLeftStrictMono A]
  [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B]

/-- Factor positivity for `A`: `Monoid.Coprod.inl a ∈ cutPositiveCone A B ↔ 1 < a`. -/
theorem cutPositiveCone_inl_iff [MulRightStrictMono A] (a : A) :
    (Monoid.Coprod.inl a : A ∗ B) ∈ cutPositiveCone A B ↔ 1 < a := by
  refine ⟨fun ha_mem ↦ ?_, fun h1a ↦ ?_⟩
  · have hw1 : (Monoid.Coprod.inl a : A ∗ B) ≠ 1 := ha_mem.1
    have ha1 : a ≠ 1 := fun h ↦ hw1 (by rw [h, map_one])
    rcases lt_or_gt_of_ne ha1 with ha_lt | ha_gt
    · exfalso
      refine notMem_cutPositiveCone_of_Ico_le (w := (Monoid.Coprod.inl a : A ∗ B))
        zero_lt_one (fun x hx ↦ ?_) ha_mem
      rw [supportInf_inl ha1, zero_add] at hx
      rcases eq_or_lt_of_le hx.1 with rfl | hpos
      · simp
      · exact cutRho_inl_le_of_pos_of_lt_one ha_lt x hpos
    · exact ha_gt
  · have ha1 : a ≠ 1 := h1a.ne'
    refine ⟨fun h ↦ ha1 (Monoid.Coprod.inl_injective (h.trans (map_one _).symm)), 1,
      zero_lt_one, fun x hx ↦ ?_⟩
    rw [supportInf_inl ha1, zero_add] at hx
    rcases eq_or_lt_of_le hx.1 with rfl | hpos
    · simp
    · exact (one_lt_iff_le_cutRho_inl_of_pos (B := B) ha1).mp h1a x hpos

/-- Factor positivity for `B`: `Monoid.Coprod.inr b ∈ cutPositiveCone A B ↔ 1 < b`. -/
theorem cutPositiveCone_inr_iff [MulRightStrictMono B] (b : B) :
    (Monoid.Coprod.inr b : A ∗ B) ∈ cutPositiveCone A B ↔ 1 < b := by
  refine ⟨fun hb_mem ↦ ?_, fun h1b ↦ ?_⟩
  · have hw1 : (Monoid.Coprod.inr b : A ∗ B) ≠ 1 := hb_mem.1
    have hb1 : b ≠ 1 := fun h ↦ hw1 (by rw [h, map_one])
    rcases lt_or_gt_of_ne hb1 with hb_lt | hb_gt
    · exfalso
      refine notMem_cutPositiveCone_of_Ico_le (w := (Monoid.Coprod.inr b : A ∗ B))
        zero_lt_one (fun x hx ↦ ?_) hb_mem
      rw [supportInf_inr hb1] at hx
      rcases eq_or_lt_of_le hx.1 with heq | hlt
      · rw [← heq, cutRho_inr, cutRhoB_apply_one_half]
      · exact cutRho_inr_le_of_half_lt_of_lt_one hb_lt x hlt
    · exact hb_gt
  · have hb1 : b ≠ 1 := h1b.ne'
    refine ⟨fun h ↦ hb1 (Monoid.Coprod.inr_injective (h.trans (map_one _).symm)), 1,
      zero_lt_one, fun x hx ↦ ?_⟩
    rw [supportInf_inr hb1] at hx
    rcases eq_or_lt_of_le hx.1 with heq | hlt
    · rw [← heq, cutRho_inr, cutRhoB_apply_one_half]
    · exact (one_lt_iff_le_cutRho_inr_of_half_lt (A := A) hb1).mp h1b x hlt

end FactorExtensions

/-- The canonical bi-invariant linear order on `A ∗ B` induced by `cutPositiveCone A B`. -/
@[instance_reducible]
noncomputable def cutBiOrder (A B : Type*) [Group A] [Countable A] [LinearOrder A]
    [MulLeftStrictMono A] [MulRightStrictMono A] [Group B] [Countable B] [LinearOrder B]
    [MulLeftStrictMono B] [MulRightStrictMono B] : LinearOrder (A ∗ B) :=
  (isBiPositiveCone_cutPositiveCone (A := A) (B := B)).isLeftPositiveCone.linearOrder

section BiOrder

variable {A B : Type*} [Group A] [Countable A] [LinearOrder A] [MulLeftStrictMono A]
  [MulRightStrictMono A] [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B]
  [MulRightStrictMono B]

/-- Weak inequality in `cutBiOrder A B`. -/
theorem cutBiOrder_le_iff (w₁ w₂ : A ∗ B) :
    (cutBiOrder A B).le w₁ w₂ ↔ w₁ = w₂ ∨ w₁⁻¹ * w₂ ∈ cutPositiveCone A B :=
  (isBiPositiveCone_cutPositiveCone (A := A) (B := B)).isLeftPositiveCone.linearOrder_le_iff w₁ w₂

/-- Strict inequality in `cutBiOrder A B`. -/
theorem cutBiOrder_lt_iff (w₁ w₂ : A ∗ B) :
    (cutBiOrder A B).lt w₁ w₂ ↔ w₁⁻¹ * w₂ ∈ cutPositiveCone A B :=
  (isBiPositiveCone_cutPositiveCone (A := A) (B := B)).isLeftPositiveCone.linearOrder_lt_iff w₁ w₂

/-- Left-multiplication strict monotonicity for `cutBiOrder A B`. -/
theorem cutBiOrder_mulLeftStrictMono :
    @MulLeftStrictMono (A ∗ B) _ (cutBiOrder A B).toLT :=
  (isBiPositiveCone_cutPositiveCone (A := A) (B := B)).isLeftPositiveCone.mulLeftStrictMono

/-- Right-multiplication strict monotonicity for `cutBiOrder A B`. -/
theorem cutBiOrder_mulRightStrictMono :
    @MulRightStrictMono (A ∗ B) _ (cutBiOrder A B).toLT :=
  (isBiPositiveCone_cutPositiveCone (A := A) (B := B)).mulRightStrictMono

/-- `cutBiOrder A B` strictly extends the order on `A` along `Monoid.Coprod.inl`. -/
theorem cutBiOrder_inl_lt_iff (a₁ a₂ : A) :
    (cutBiOrder A B).lt (Monoid.Coprod.inl a₁) (Monoid.Coprod.inl a₂) ↔ a₁ < a₂ := by
  rw [cutBiOrder_lt_iff, ← map_inv, ← map_mul, cutPositiveCone_inl_iff]
  exact ⟨fun h ↦ by simpa using mul_lt_mul_left h a₁, fun h ↦ by simpa using mul_lt_mul_left h a₁⁻¹⟩

/-- `cutBiOrder A B` extends the weak order on `A` along `Monoid.Coprod.inl`. -/
theorem cutBiOrder_inl_le_iff (a₁ a₂ : A) :
    (cutBiOrder A B).le (Monoid.Coprod.inl a₁) (Monoid.Coprod.inl a₂) ↔ a₁ ≤ a₂ := by
  rw [cutBiOrder_le_iff, ← map_inv, ← map_mul, cutPositiveCone_inl_iff,
    Monoid.Coprod.inl_injective.eq_iff, le_iff_eq_or_lt]
  exact or_congr_right ⟨fun h ↦ by simpa using mul_lt_mul_left h a₁,
    fun h ↦ by simpa using mul_lt_mul_left h a₁⁻¹⟩

/-- `cutBiOrder A B` strictly extends the order on `B` along `Monoid.Coprod.inr`. -/
theorem cutBiOrder_inr_lt_iff (b₁ b₂ : B) :
    (cutBiOrder A B).lt (Monoid.Coprod.inr b₁) (Monoid.Coprod.inr b₂) ↔ b₁ < b₂ := by
  rw [cutBiOrder_lt_iff, ← map_inv, ← map_mul, cutPositiveCone_inr_iff]
  exact ⟨fun h ↦ by simpa using mul_lt_mul_left h b₁, fun h ↦ by simpa using mul_lt_mul_left h b₁⁻¹⟩

/-- `cutBiOrder A B` extends the weak order on `B` along `Monoid.Coprod.inr`. -/
theorem cutBiOrder_inr_le_iff (b₁ b₂ : B) :
    (cutBiOrder A B).le (Monoid.Coprod.inr b₁) (Monoid.Coprod.inr b₂) ↔ b₁ ≤ b₂ := by
  rw [cutBiOrder_le_iff, ← map_inv, ← map_mul, cutPositiveCone_inr_iff,
    Monoid.Coprod.inr_injective.eq_iff, le_iff_eq_or_lt]
  exact or_congr_right ⟨fun h ↦ by simpa using mul_lt_mul_left h b₁,
    fun h ↦ by simpa using mul_lt_mul_left h b₁⁻¹⟩

/-- **Theorem 3.1(i)**: if `(A, ≤)` and `(B, ≤)` are countable bi-ordered
groups, then `A ∗ B` admits a bi-invariant linear order extending the orders on both `A` and
`B`. -/
theorem exists_biOrder_coprod_extending_of_countable :
    ∃ l : LinearOrder (A ∗ B),
      @MulLeftStrictMono (A ∗ B) _ l.toLT ∧
      @MulRightStrictMono (A ∗ B) _ l.toLT ∧
      (∀ a₁ a₂ : A, l.le (Monoid.Coprod.inl a₁) (Monoid.Coprod.inl a₂) ↔ a₁ ≤ a₂) ∧
      (∀ b₁ b₂ : B, l.le (Monoid.Coprod.inr b₁) (Monoid.Coprod.inr b₂) ↔ b₁ ≤ b₂) :=
  ⟨cutBiOrder A B,
    cutBiOrder_mulLeftStrictMono,
    cutBiOrder_mulRightStrictMono,
    cutBiOrder_inl_le_iff,
    cutBiOrder_inr_le_iff⟩

end BiOrder

end PositiveCone

end Papers.arxiv_2606_13838

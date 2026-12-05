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

public import Papers.arxiv_2606_13838.AutomorphismLayers
public import Papers.arxiv_2606_13838.BlowUpAction
public import Papers.arxiv_2606_13838.PeriodicLifts
public import Papers.arxiv_2606_13838.PingPongAction
public import Papers.arxiv_2606_13838.PingPongGeometry
public import Papers.arxiv_2606_13838.Preliminaries

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Automorphism Conjugacy for the Periodic Ping-Pong Action

This file formalizes Section 3.1 (Lemma 3.12) of Alonso–Rivas
(`arXiv:2606.13838`) under standard Lean axioms, building on the factor conjugators, alternating
words, and nested ping-pong layers in `AutomorphismLayers`: given countable left-ordered groups
`A` and `B` and order-preserving automorphisms `f : A ≃*o A`, `g : B ≃*o B`, there exists an
increasing homeomorphism `widetildeRhoConj f g : ℝ ≃o ℝ` fixing `(1/2)ℤ` pointwise and
conjugating `widetildeRho A B` to `widetildeRho A B ∘ (f ∗ g)`.

## Main declarations

- `Papers.arxiv_2606_13838.widetildeRhoConj`: uniform limit of recursive stage conjugators on
  the nested Cantor-type ping-pong layers.
- `Papers.arxiv_2606_13838.widetildeRhoConj_apply_half_int`,
  `Papers.arxiv_2606_13838.widetildeRhoConj_apply_int`,
  `Papers.arxiv_2606_13838.widetildeRhoConj_apply_zero`,
  `Papers.arxiv_2606_13838.widetildeRhoConj_apply_one_half`,
  `Papers.arxiv_2606_13838.widetildeRhoConj_eq_self_of_mem_setI`: fixed-point properties.
- `Papers.arxiv_2606_13838.widetildeRhoConj_conj`,
  `Papers.arxiv_2606_13838.widetildeRhoConj_conj_apply`,
  `Papers.arxiv_2606_13838.exists_orderIso_conj_widetildeRho`,
  `Papers.arxiv_2606_13838.exists_homeomorph_conj_widetildeRho`:
  Lemma 3.12.

## Source correspondence

Corresponds to `Biorders_V6.tex`,
Section 3.1, Lemma 3.12 (`\label{lem functor}`, lines 714–760).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_13838

open Filter Function
open scoped Monoid.Coprod Topology

/-! ### Patching order isomorphisms and recursive conjugacy sequence -/

section PatchAndStages

section Patching

private noncomputable def patchFun {ι : Type*} (h₀ : ℝ → ℝ) (L R : ι → ℝ) (φ : ι → ℝ → ℝ)
    (x : ℝ) : ℝ := by
  classical
  exact if hx : ∃ i : ι, x ∈ Set.Icc (L i) (R i) then φ hx.choose x else h₀ x

private lemma patchFun_of_mem {ι : Type*} {h₀ : ℝ → ℝ} {L R : ι → ℝ} {φ : ι → ℝ → ℝ}
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Icc (L i) (R i)) (Set.Icc (L j) (R j)))
    {i : ι} {x : ℝ} (hx : x ∈ Set.Icc (L i) (R i)) : patchFun h₀ L R φ x = φ i x := by
  classical
  dsimp only [patchFun]
  split_ifs with hex
  · have hch : hex.choose = i := by
      by_contra hne; exact Set.disjoint_left.mp (hdisj hne) hex.choose_spec hx
    rw [hch]
  · exact absurd ⟨i, hx⟩ hex

private lemma patchFun_of_notMem {ι : Type*} {h₀ : ℝ → ℝ} {L R : ι → ℝ} {φ : ι → ℝ → ℝ}
    {x : ℝ} (hx : ¬ ∃ i : ι, x ∈ Set.Icc (L i) (R i)) : patchFun h₀ L R φ x = h₀ x := by
  classical
  dsimp only [patchFun]
  split_ifs
  rfl

private lemma mem_Icc_image_iff (e : ℝ ≃o ℝ) (a b y : ℝ) :
    y ∈ Set.Icc (e a) (e b) ↔ e.symm y ∈ Set.Icc a b := by
  have h1 := e.le_iff_le (x := a) (y := e.symm y)
  have h2 := e.le_iff_le (x := e.symm y) (y := b)
  simp only [e.apply_symm_apply] at h1 h2; simp only [Set.mem_Icc, h1, h2]

private lemma pairwise_disjoint_image {ι : Type*} (e : ℝ ≃o ℝ) (L R : ι → ℝ)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Icc (L i) (R i)) (Set.Icc (L j) (R j))) :
    Pairwise fun i j ↦ Disjoint (Set.Icc (e (L i)) (e (R i))) (Set.Icc (e (L j)) (e (R j))) := by
  intro i j hij; rw [Set.disjoint_left]; intro y hyi hyj
  rw [mem_Icc_image_iff] at hyi hyj; exact Set.disjoint_left.mp (hdisj hij) hyi hyj

private noncomputable def patchOrderIso {ι : Type*} (h₀ : ℝ ≃o ℝ) (L R : ι → ℝ)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Icc (L i) (R i)) (Set.Icc (L j) (R j)))
    (φ : ι → ℝ ≃o ℝ) (hL : ∀ i, φ i (L i) = h₀ (L i)) (hR : ∀ i, φ i (R i) = h₀ (R i)) :
    ℝ ≃o ℝ where
  toFun := patchFun h₀ L R (fun i ↦ φ i)
  invFun := patchFun h₀.symm (fun i ↦ h₀ (L i)) (fun i ↦ h₀ (R i)) (fun i ↦ (φ i).symm)
  left_inv x := by
    have hdisj' := pairwise_disjoint_image h₀ L R hdisj
    by_cases hx : ∃ i : ι, x ∈ Set.Icc (L i) (R i)
    · obtain ⟨i, hxi⟩ := hx
      rw [patchFun_of_mem hdisj hxi]
      have himg : φ i x ∈ Set.Icc (h₀ (L i)) (h₀ (R i)) := by
        rw [← hL i, ← hR i, mem_Icc_image_iff, (φ i).symm_apply_apply]; exact hxi
      rw [patchFun_of_mem hdisj' himg, (φ i).symm_apply_apply]
    · rw [patchFun_of_notMem hx]
      have hnot : ¬ ∃ i : ι, h₀ x ∈ Set.Icc (h₀ (L i)) (h₀ (R i)) := by
        rintro ⟨i, hi⟩; rw [mem_Icc_image_iff, h₀.symm_apply_apply] at hi; exact hx ⟨i, hi⟩
      rw [patchFun_of_notMem hnot, h₀.symm_apply_apply]
  right_inv y := by
    have hdisj' := pairwise_disjoint_image h₀ L R hdisj
    by_cases hy : ∃ i : ι, y ∈ Set.Icc (h₀ (L i)) (h₀ (R i))
    · obtain ⟨i, hyi⟩ := hy
      rw [patchFun_of_mem hdisj' hyi]
      have hpre : (φ i).symm y ∈ Set.Icc (L i) (R i) := by
        rw [← hL i, ← hR i, mem_Icc_image_iff] at hyi; exact hyi
      rw [patchFun_of_mem hdisj hpre, (φ i).apply_symm_apply]
    · rw [patchFun_of_notMem hy]
      have hnot : ¬ ∃ i : ι, h₀.symm y ∈ Set.Icc (L i) (R i) := by
        rintro ⟨i, hi⟩; exact hy ⟨i, (mem_Icc_image_iff h₀ (L i) (R i) y).mpr hi⟩
      rw [patchFun_of_notMem hnot, h₀.apply_symm_apply]
  map_rel_iff' := by
    have hstrict : StrictMono (patchFun h₀ L R (fun i ↦ φ i)) := by
      intro x y hxy
      by_cases hx : ∃ i : ι, x ∈ Set.Icc (L i) (R i) <;>
        by_cases hy : ∃ j : ι, y ∈ Set.Icc (L j) (R j)
      · obtain ⟨i, hxi⟩ := hx; obtain ⟨j, hyj⟩ := hy
        rw [patchFun_of_mem hdisj hxi, patchFun_of_mem hdisj hyj]
        by_cases hij : i = j
        · subst hij; exact (φ i).strictMono hxy
        · have hR_lt_L : R i < L j := by
            by_contra! hle
            exact Set.disjoint_left.mp (hdisj hij)
              ⟨le_max_left _ _, max_le (hxi.1.trans hxi.2) hle⟩
              ⟨le_max_right _ _, max_le (by linarith [hxi.1, hyj.2]) (hyj.1.trans hyj.2)⟩
          calc φ i x ≤ φ i (R i) := (φ i).monotone hxi.2
            _ = h₀ (R i) := hR i
            _ < h₀ (L j) := h₀.strictMono hR_lt_L
            _ = φ j (L j) := (hL j).symm
            _ ≤ φ j y := (φ j).monotone hyj.1
      · obtain ⟨i, hxi⟩ := hx
        rw [patchFun_of_mem hdisj hxi, patchFun_of_notMem hy]
        have hR_lt : R i < y := by by_contra! hle; exact hy ⟨i, hxi.1.trans hxy.le, hle⟩
        calc φ i x ≤ φ i (R i) := (φ i).monotone hxi.2
          _ = h₀ (R i) := hR i
          _ < h₀ y := h₀.strictMono hR_lt
      · obtain ⟨j, hyj⟩ := hy
        rw [patchFun_of_notMem hx, patchFun_of_mem hdisj hyj]
        have hx_lt : x < L j := by by_contra! hle; exact hx ⟨j, hle, hxy.le.trans hyj.2⟩
        calc h₀ x < h₀ (L j) := h₀.strictMono hx_lt
          _ = φ j (L j) := (hL j).symm
          _ ≤ φ j y := (φ j).monotone hyj.1
      · rw [patchFun_of_notMem hx, patchFun_of_notMem hy]; exact h₀.strictMono hxy
    intro _ _; exact hstrict.le_iff_le

private lemma patchOrderIso_apply_of_mem {ι : Type*} (h₀ : ℝ ≃o ℝ) (L R : ι → ℝ)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Icc (L i) (R i)) (Set.Icc (L j) (R j)))
    (φ : ι → ℝ ≃o ℝ) (hL : ∀ i, φ i (L i) = h₀ (L i)) (hR : ∀ i, φ i (R i) = h₀ (R i))
    {i : ι} {x : ℝ} (hx : x ∈ Set.Icc (L i) (R i)) :
    patchOrderIso h₀ L R hdisj φ hL hR x = φ i x := by
  change patchFun h₀ L R (fun i ↦ φ i) x = φ i x
  exact patchFun_of_mem hdisj hx

private lemma patchOrderIso_apply_of_notMem {ι : Type*} (h₀ : ℝ ≃o ℝ) (L R : ι → ℝ)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Icc (L i) (R i)) (Set.Icc (L j) (R j)))
    (φ : ι → ℝ ≃o ℝ) (hL : ∀ i, φ i (L i) = h₀ (L i)) (hR : ∀ i, φ i (R i) = h₀ (R i))
    {x : ℝ} (hx : ¬ ∃ i : ι, x ∈ Set.Icc (L i) (R i)) :
    patchOrderIso h₀ L R hdisj φ hL hR x = h₀ x := by
  change patchFun h₀ L R (fun i ↦ φ i) x = h₀ x
  exact patchFun_of_notMem hx

end Patching

section Stages

variable {A B : Type*} [Group A] [Countable A] [LinearOrder A] [MulLeftStrictMono A]
  [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B]

private noncomputable def conjFactor (f : A ≃*o A) (g : B ≃*o B) (r : Bool) : ℝ ≃o ℝ :=
  if r then widetildeHA f else widetildeHB g

omit [MulLeftStrictMono A] [MulLeftStrictMono B] in
private lemma conjFactor_fix_endpoints (f : A ≃*o A) (g : B ≃*o B) (r : Bool) (j : ℤ) :
    conjFactor f g r (baseLeft r j) = baseLeft r j ∧
      conjFactor f g r (baseRight r j) = baseRight r j := by
  cases r
  · simp only [conjFactor, Bool.false_eq_true, ↓reduceIte, baseLeft_false, baseRight_false]
    exact ⟨widetildeHB_eq_self_of_mem_Icc_ref g (j - 1) ⟨by push_cast; linarith,
      by push_cast; linarith⟩, widetildeHB_eq_self_of_mem_Icc_ref g j ⟨le_rfl, by linarith⟩⟩
  · simp only [conjFactor, ↓reduceIte, baseLeft_true, baseRight_true]
    exact ⟨widetildeHA_eq_self_of_mem_Icc_ref f (j - 1) ⟨by push_cast; linarith,
      by push_cast; linarith⟩, widetildeHA_eq_self_of_mem_Icc_ref f j ⟨le_rfl, by linarith⟩⟩

private noncomputable def localConj (f : A ≃*o A) (g : B ≃*o B) {k : ℕ}
    (c : LevelComp A B k) : ℝ ≃o ℝ :=
  widetildeRho A B (c.word.map f g).eval * conjFactor f g c.r * (widetildeRho A B c.word.eval).symm

private lemma localConj_apply {f : A ≃*o A} {g : B ≃*o B} {k : ℕ} (c : LevelComp A B k)
    (x : ℝ) : localConj f g c x = widetildeRho A B (c.word.map f g).eval
      (conjFactor f g c.r ((widetildeRho A B c.word.eval).symm x)) := rfl

private noncomputable def conjStageData (f : A ≃*o A) (g : B ≃*o B) :
    (n : ℕ) → Σ' (h : ℝ ≃o ℝ),
      (∀ (c : LevelComp A B n) (x : ℝ), x ∈ compInterval c.word c.shift →
        h x = widetildeRho A B (c.word.map f g).eval ((widetildeRho A B c.word.eval).symm x))
  | 0 => ⟨widetildeH0 f g, fun ⟨_, _, w, j⟩ x hx ↦ by
      rw [mem_compInterval_iff] at hx
      cases w with
      | baseA a ha =>
        dsimp only at hx
        rw [baseInterval_false] at hx
        obtain ⟨z, hz, rfl⟩ := hx
        have ha' : f a ≠ 1 := fun h ↦ ha (f.injective (h.trans (map_one f).symm))
        have hCA := widetildeRhoA_image_setIA_subset_setCA ha'
          ⟨z, setCB_subset_setIA ((mem_setCB_iff z).mpr ⟨j, hz⟩), rfl⟩
        simp only [AltWord.eval_baseA, AltWord.map_baseA, widetildeRho_inl,
          OrderIso.symm_apply_apply]
        rw [widetildeH0_apply, widetildeHA_conj_cancel, widetildeHA_eq_self_of_mem_compCB f j hz,
          widetildeHB_eq_self_of_mem_setCA g hCA]
      | baseB b hb =>
        dsimp only at hx
        rw [baseInterval_true] at hx
        obtain ⟨z, hz, rfl⟩ := hx
        have hb' : g b ≠ 1 := fun h ↦ hb (g.injective (h.trans (map_one g).symm))
        have hCB := widetildeRhoB_image_setIB_subset_setCB hb'
          ⟨z, setCA_subset_setIB ((mem_setCA_iff z).mpr ⟨j, hz⟩), rfl⟩
        simp only [AltWord.eval_baseB, AltWord.map_baseB, widetildeRho_inr,
          OrderIso.symm_apply_apply]
        rw [widetildeH0_def, ← widetildeHA_comm_widetildeHB]
        change widetildeHA f (widetildeHB g (widetildeRhoB B b z)) = widetildeRhoB B (g b) z
        rw [widetildeHB_conj_cancel, widetildeHB_eq_self_of_mem_compCA g j hz,
          widetildeHA_eq_self_of_mem_setCB f hCB]⟩
  | n + 1 =>
      let prev := conjStageData f g n
      let hₙ := prev.1; let ihₙ := prev.2
      let L : LevelComp A B n → ℝ := fun c ↦ compLeft c.word c.shift
      let R : LevelComp A B n → ℝ := fun c ↦ compRight c.word c.shift
      have hdisj : Pairwise fun c₁ c₂ : LevelComp A B n ↦
          Disjoint (Set.Icc (L c₁) (R c₁)) (Set.Icc (L c₂) (R c₂)) := fun c₁ c₂ hne ↦ by
        simpa only [L, R, ← compInterval_eq_Icc] using disjoint_compInterval (A := A) (B := B) n hne
      have hL : ∀ c : LevelComp A B n, localConj f g c (L c) = hₙ (L c) := fun c ↦ by
        rw [ihₙ c (L c) (compLeft_mem_compInterval c.word c.shift)]
        dsimp only [L]
        rw [localConj_apply, compLeft_def, OrderIso.symm_apply_apply,
          (conjFactor_fix_endpoints f g c.r c.shift).1]
      have hR : ∀ c : LevelComp A B n, localConj f g c (R c) = hₙ (R c) := fun c ↦ by
        rw [ihₙ c (R c) (compRight_mem_compInterval c.word c.shift)]
        dsimp only [R]
        rw [localConj_apply, compRight_def, OrderIso.symm_apply_apply,
          (conjFactor_fix_endpoints f g c.r c.shift).2]
      ⟨patchOrderIso hₙ L R hdisj (localConj f g) hL hR, by
        rintro ⟨l', r', w', j'⟩ x hx
        cases r'
        · obtain ⟨w₀, a, ha, rfl⟩ := altWord_succ_false w'
          dsimp only at hx
          rw [mem_compInterval_iff, baseInterval_false] at hx
          obtain ⟨z, hz, rfl⟩ := hx
          obtain ⟨j₀, hj₀, _⟩ := widetildeRhoA_image_compCB_subset (A := A) ha j'
          let c₀ : LevelComp A B n := ⟨l', true, w₀, j₀⟩
          have hx_in : widetildeRho A B (w₀.snocA a ha).eval z ∈ Set.Icc (L c₀) (R c₀) := by
            rw [← compInterval_eq_Icc, mem_compInterval_iff, baseInterval_true, AltWord.eval_snocA,
              map_mul, RelIso.mul_apply, widetildeRho_inl]
            exact ⟨widetildeRhoA A a z, hj₀ ⟨z, hz, rfl⟩, rfl⟩
          rw [patchOrderIso_apply_of_mem hₙ L R hdisj (localConj f g) hL hR hx_in, localConj_apply,
            OrderIso.symm_apply_apply]
          simp only [c₀, AltWord.eval_snocA, AltWord.map_snocA, map_mul, RelIso.mul_apply,
            widetildeRho_inl, OrderIso.symm_apply_apply, conjFactor, ↓reduceIte,
            widetildeHA_conj_cancel, widetildeHA_eq_self_of_mem_compCB f j' hz]
        · obtain ⟨w₀, b, hb, rfl⟩ := altWord_succ_true w'
          dsimp only at hx
          rw [mem_compInterval_iff, baseInterval_true] at hx
          obtain ⟨z, hz, rfl⟩ := hx
          obtain ⟨j₀, hj₀, _⟩ := widetildeRhoB_image_compCA_subset (B := B) hb j'
          let c₀ : LevelComp A B n := ⟨l', false, w₀, j₀⟩
          have hx_in : widetildeRho A B (w₀.snocB b hb).eval z ∈ Set.Icc (L c₀) (R c₀) := by
            rw [← compInterval_eq_Icc, mem_compInterval_iff, baseInterval_false, AltWord.eval_snocB,
              map_mul, RelIso.mul_apply, widetildeRho_inr]
            exact ⟨widetildeRhoB B b z, hj₀ ⟨z, hz, rfl⟩, rfl⟩
          rw [patchOrderIso_apply_of_mem hₙ L R hdisj (localConj f g) hL hR hx_in, localConj_apply,
            OrderIso.symm_apply_apply]
          simp only [c₀, AltWord.eval_snocB, AltWord.map_snocB, map_mul, RelIso.mul_apply,
            widetildeRho_inr, OrderIso.symm_apply_apply, conjFactor, Bool.false_eq_true, ↓reduceIte,
            widetildeHB_conj_cancel, widetildeHB_eq_self_of_mem_compCA g j' hz]⟩

private noncomputable def conjStageSeq (f : A ≃*o A) (g : B ≃*o B) (n : ℕ) : ℝ ≃o ℝ :=
  (conjStageData f g n).1

private lemma conjStageSeq_zero (f : A ≃*o A) (g : B ≃*o B) :
    conjStageSeq f g 0 = widetildeH0 f g := rfl

private lemma conjStageSeq_on_next (f : A ≃*o A) (g : B ≃*o B) (n : ℕ)
    (c : LevelComp A B n) {x : ℝ} (hx : x ∈ compInterval c.word c.shift) :
    conjStageSeq f g n x =
      widetildeRho A B (c.word.map f g).eval ((widetildeRho A B c.word.eval).symm x) :=
  (conjStageData f g n).2 c x hx

private lemma conjStageSeq_succ_of_mem (f : A ≃*o A) (g : B ≃*o B) (n : ℕ)
    (c : LevelComp A B n) {x : ℝ} (hx : x ∈ compInterval c.word c.shift) :
    conjStageSeq f g (n + 1) x = localConj f g c x := by
  dsimp only [conjStageSeq, conjStageData]
  exact patchOrderIso_apply_of_mem _ _ _ _ _ _ _ (by rwa [← compInterval_eq_Icc])

private lemma conjStageSeq_succ_of_notMem (f : A ≃*o A) (g : B ≃*o B) (n : ℕ)
    {x : ℝ} (hx : x ∉ layerC A B (n + 1)) :
    conjStageSeq f g (n + 1) x = conjStageSeq f g n x := by
  dsimp only [conjStageSeq, conjStageData]
  refine patchOrderIso_apply_of_notMem _ _ _ _ _ _ _ ?_
  rintro ⟨c, hc⟩; rw [← compInterval_eq_Icc] at hc; exact hx (mem_layerC_succ_iff.mpr ⟨c, hc⟩)

private lemma conjStageSeq_apply_half_int (f : A ≃*o A) (g : B ≃*o B) (n : ℕ) (m : ℤ) :
    conjStageSeq f g n ((m : ℝ) / 2) = (m : ℝ) / 2 := by
  induction n with
  | zero => exact widetildeH0_apply_half_int f g m
  | succ k ih => rw [conjStageSeq_succ_of_notMem f g k (half_int_notMem_layerC_succ k m), ih]

private lemma conjStageSeq_eq_self_of_mem_setI (f : A ≃*o A) (g : B ≃*o B) (n : ℕ)
    {x : ℝ} (hx : x ∈ setI) : conjStageSeq f g n x = x := by
  have hx0 : x ∉ layerC A B 0 := by
    rw [layerC_zero]; rwa [← Set.mem_compl_iff, compl_union_setCA_setCB]
  induction n with
  | zero => exact widetildeH0_eq_self_of_mem_setI f g hx
  | succ k ih =>
      rw [conjStageSeq_succ_of_notMem f g k (fun h ↦ hx0 (layerC_antitone (Nat.zero_le _) h)), ih]

private lemma conjStageSeq_image_compInterval (f : A ≃*o A) (g : B ≃*o B) (n : ℕ)
    (c : LevelComp A B n) :
    conjStageSeq f g n '' compInterval c.word c.shift = compInterval (c.word.map f g) c.shift := by
  ext y
  simp only [Set.mem_image, mem_compInterval_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    rw [conjStageSeq_on_next f g n c ((mem_compInterval_iff _ _ _).mpr ⟨z, hz, rfl⟩),
      OrderIso.symm_apply_apply]
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨widetildeRho A B c.word.eval z, ⟨z, hz, rfl⟩, ?_⟩
    rw [conjStageSeq_on_next f g n c ((mem_compInterval_iff _ _ _).mpr ⟨z, hz, rfl⟩),
      OrderIso.symm_apply_apply]

omit [MulLeftStrictMono A] [MulLeftStrictMono B] in
private lemma conjFactor_mem_baseInterval (f : A ≃*o A) (g : B ≃*o B) (r : Bool) (j : ℤ) {z : ℝ}
    (hz : z ∈ baseInterval r j) : conjFactor f g r z ∈ baseInterval r j := by
  rw [baseInterval_eq_Icc] at hz ⊢
  have hfix := conjFactor_fix_endpoints f g r j
  exact ⟨by simpa [hfix.1] using (conjFactor f g r).monotone hz.1,
    by simpa [hfix.2] using (conjFactor f g r).monotone hz.2⟩

private lemma conjStageSeq_step_bound (f : A ≃*o A) (g : B ≃*o B) (n : ℕ) (x : ℝ) :
    |conjStageSeq f g (n + 1) x - conjStageSeq f g n x| ≤ (2 / 5 : ℝ) * (1 / 3) ^ (n + 1) := by
  by_cases hx : x ∈ layerC A B (n + 1)
  · obtain ⟨c, hc⟩ := mem_layerC_succ_iff.mp hx
    have h1 : conjStageSeq f g (n + 1) x ∈ compInterval (c.word.map f g) c.shift := by
      rw [conjStageSeq_succ_of_mem f g n c hc, localConj_apply]
      rw [mem_compInterval_iff] at hc ⊢
      obtain ⟨z, hz, hzx⟩ := hc
      exact ⟨_, conjFactor_mem_baseInterval f g c.r c.shift (by simpa [← hzx] using hz), rfl⟩
    have h0 : conjStageSeq f g n x ∈ compInterval (c.word.map f g) c.shift := by
      rw [← conjStageSeq_image_compInterval f g n c]; exact ⟨x, hc, rfl⟩
    rw [compInterval_eq_Icc] at h1 h0
    have hdiam := compRight_sub_compLeft_le (c.word.map f g) c.shift
    exact abs_sub_le_iff.mpr ⟨by linarith [h1.2, h0.1], by linarith [h0.2, h1.1]⟩
  · rw [conjStageSeq_succ_of_notMem f g n hx, sub_self, abs_zero]; positivity

private lemma conjStageSeq_symm_step_bound (f : A ≃*o A) (g : B ≃*o B) (n : ℕ) (y : ℝ) :
    |(conjStageSeq f g (n + 1)).symm y - (conjStageSeq f g n).symm y| ≤
      (2 / 5 : ℝ) * (1 / 3) ^ (n + 1) := by
  by_cases hy : ∃ c : LevelComp A B n, y ∈ compInterval (c.word.map f g) c.shift
  · obtain ⟨c, hc⟩ := hy
    have h0 : (conjStageSeq f g n).symm y ∈ compInterval c.word c.shift := by
      rw [← conjStageSeq_image_compInterval f g n c] at hc
      obtain ⟨x, hx, rfl⟩ := hc; rwa [OrderIso.symm_apply_apply]
    have h1 : (conjStageSeq f g (n + 1)).symm y ∈ compInterval c.word c.shift := by
      have hpre_mem : ∀ z ∈ baseInterval c.r c.shift,
          (conjFactor f g c.r).symm z ∈ baseInterval c.r c.shift := fun z hz ↦ by
        rw [baseInterval_eq_Icc] at hz ⊢
        have hfix := conjFactor_fix_endpoints f g c.r c.shift
        refine ⟨?_, ?_⟩
        · have h := (conjFactor f g c.r).symm.monotone hz.1
          rwa [(conjFactor f g c.r).symm_apply_eq.mpr hfix.1.symm] at h
        · have h := (conjFactor f g c.r).symm.monotone hz.2
          rwa [(conjFactor f g c.r).symm_apply_eq.mpr hfix.2.symm] at h
      have himg : conjStageSeq f g (n + 1) '' compInterval c.word c.shift =
          compInterval (c.word.map f g) c.shift := by
        ext w
        simp only [Set.mem_image, mem_compInterval_iff]
        refine ⟨?_, fun ⟨z, hz, hw⟩ ↦ ?_⟩
        · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
          rw [conjStageSeq_succ_of_mem f g n c ((mem_compInterval_iff _ _ _).mpr ⟨z, hz, rfl⟩),
            localConj_apply, OrderIso.symm_apply_apply]
          exact ⟨_, conjFactor_mem_baseInterval f g c.r c.shift hz, rfl⟩
        · have hz' := hpre_mem z hz
          have hmem : widetildeRho A B c.word.eval ((conjFactor f g c.r).symm z) ∈
              compInterval c.word c.shift := (mem_compInterval_iff _ _ _).mpr ⟨_, hz', rfl⟩
          refine ⟨widetildeRho A B c.word.eval ((conjFactor f g c.r).symm z),
            ⟨_, hz', rfl⟩, ?_⟩
          rw [conjStageSeq_succ_of_mem f g n c hmem, localConj_apply,
            OrderIso.symm_apply_apply, OrderIso.apply_symm_apply, hw]
      rw [← himg] at hc; obtain ⟨x, hx, rfl⟩ := hc; rwa [OrderIso.symm_apply_apply]
    rw [compInterval_eq_Icc] at h1 h0
    have hdiam := compRight_sub_compLeft_le c.word c.shift
    exact abs_sub_le_iff.mpr ⟨by linarith [h1.2, h0.1], by linarith [h0.2, h1.1]⟩
  · have heq : (conjStageSeq f g (n + 1)).symm y = (conjStageSeq f g n).symm y := by
      apply (conjStageSeq f g (n + 1)).injective; rw [OrderIso.apply_symm_apply]
      have hnot : (conjStageSeq f g n).symm y ∉ layerC A B (n + 1) := fun hmem ↦ by
        obtain ⟨c, hc⟩ := mem_layerC_succ_iff.mp hmem
        exact hy ⟨c, by rw [← conjStageSeq_image_compInterval f g n c]; exact ⟨_, hc,
          OrderIso.apply_symm_apply _ y⟩⟩
      rw [conjStageSeq_succ_of_notMem f g n hnot, OrderIso.apply_symm_apply]
    rw [heq, sub_self, abs_zero]; positivity

private lemma widetildeRhoA_one_apply (x : ℝ) : widetildeRhoA A 1 x = x := by
  rw [map_one, RelIso.one_apply]

private lemma widetildeRhoB_one_apply (x : ℝ) : widetildeRhoB B 1 x = x := by
  rw [map_one, RelIso.one_apply]

private lemma widetildeRhoA_mul_apply (a₁ a₂ : A) (x : ℝ) :
    widetildeRhoA A a₁ (widetildeRhoA A a₂ x) = widetildeRhoA A (a₁ * a₂) x := by
  rw [← RelIso.mul_apply, ← map_mul]

private lemma widetildeRhoB_mul_apply (b₁ b₂ : B) (x : ℝ) :
    widetildeRhoB B b₁ (widetildeRhoB B b₂ x) = widetildeRhoB B (b₁ * b₂) x := by
  rw [← RelIso.mul_apply, ← map_mul]

private lemma localConj_eval (f : A ≃*o A) (g : B ≃*o B) {k : ℕ} {l r : Bool}
    (w : AltWord A B k l r) (j : ℤ) (z : ℝ) :
    localConj f g ⟨l, r, w, j⟩ (widetildeRho A B w.eval z) =
      widetildeRho A B (w.map f g).eval (conjFactor f g r z) := by
  rw [localConj_apply, OrderIso.symm_apply_apply]

private lemma localConj_consA_eval (f : A ≃*o A) (g : B ≃*o B) (a : A) (ha : a ≠ 1)
    {k : ℕ} {r : Bool} (w : AltWord A B k true r) (j : ℤ) (z : ℝ) :
    localConj f g ⟨false, r, .consA a ha w, j⟩ (widetildeRhoA A a (widetildeRho A B w.eval z)) =
      widetildeRhoA A (f a) (widetildeRho A B (w.map f g).eval (conjFactor f g r z)) := by
  have h1 : widetildeRhoA A a (widetildeRho A B w.eval z) =
      widetildeRho A B (AltWord.consA a ha w).eval z := by
    rw [AltWord.eval_consA, map_mul (widetildeRho A B), RelIso.mul_apply, widetildeRho_inl]
  rw [h1, localConj_eval, AltWord.map_consA, AltWord.eval_consA, map_mul (widetildeRho A B),
    RelIso.mul_apply, widetildeRho_inl]

private lemma localConj_consB_eval (f : A ≃*o A) (g : B ≃*o B) (b : B) (hb : b ≠ 1)
    {k : ℕ} {r : Bool} (w : AltWord A B k false r) (j : ℤ) (z : ℝ) :
    localConj f g ⟨true, r, .consB b hb w, j⟩ (widetildeRhoB B b (widetildeRho A B w.eval z)) =
      widetildeRhoB B (g b) (widetildeRho A B (w.map f g).eval (conjFactor f g r z)) := by
  have h1 : widetildeRhoB B b (widetildeRho A B w.eval z) =
      widetildeRho A B (AltWord.consB b hb w).eval z := by
    rw [AltWord.eval_consB, map_mul (widetildeRho A B), RelIso.mul_apply, widetildeRho_inr]
  rw [h1, localConj_eval, AltWord.map_consB, AltWord.eval_consB, map_mul (widetildeRho A B),
    RelIso.mul_apply, widetildeRho_inr]

private lemma conjStageSeq_equivariant_aux (f : A ≃*o A) (g : B ≃*o B) :
    ∀ n : ℕ,
      (∀ (a : A) {x : ℝ}, x ∉ layerC A B n →
        conjStageSeq f g n (widetildeRho A B (Monoid.Coprod.inl a) x) =
          widetildeRho A B (Monoid.Coprod.inl (f a)) (conjStageSeq f g n x)) ∧
      (∀ (b : B) {x : ℝ}, x ∉ layerC A B n →
        conjStageSeq f g n (widetildeRho A B (Monoid.Coprod.inr b) x) =
          widetildeRho A B (Monoid.Coprod.inr (g b)) (conjStageSeq f g n x))
  | 0 => ⟨fun a x hx ↦ by
      have hxI : x ∈ setI := by
        rw [layerC_zero] at hx; rw [← compl_union_setCA_setCB]; exact hx
      have hxIA := ((mem_setI_iff x).mp hxI).1
      rw [conjStageSeq_zero, widetildeH0_eq_self_of_mem_setI f g hxI, widetildeRho_inl,
        widetildeRho_inl, widetildeH0_apply, widetildeHA_conj_cancel,
        widetildeHA_eq_self_of_mem_setIA f hxIA]
      by_cases ha : a = 1
      · subst ha; simp [widetildeHB_eq_self_of_mem_setIB g ((mem_setI_iff x).mp hxI).2]
      · exact widetildeHB_eq_self_of_mem_setCA g (widetildeRhoA_image_setIA_subset_setCA
          (fun h ↦ ha (f.injective (h.trans (map_one f).symm))) ⟨x, hxIA, rfl⟩),
    fun b x hx ↦ by
      have hxI : x ∈ setI := by
        rw [layerC_zero] at hx; rw [← compl_union_setCA_setCB]; exact hx
      have hxIB := ((mem_setI_iff x).mp hxI).2
      rw [conjStageSeq_zero, widetildeH0_eq_self_of_mem_setI f g hxI, widetildeRho_inr,
        widetildeRho_inr, widetildeH0_def, ← widetildeHA_comm_widetildeHB]
      change widetildeHA f (widetildeHB g (widetildeRhoB B b x)) = widetildeRhoB B (g b) x
      rw [widetildeHB_conj_cancel, widetildeHB_eq_self_of_mem_setIB g hxIB]
      by_cases hb : b = 1
      · subst hb; simp [widetildeHA_eq_self_of_mem_setIA f ((mem_setI_iff x).mp hxI).1]
      · exact widetildeHA_eq_self_of_mem_setCB f (widetildeRhoB_image_setIB_subset_setCB
          (fun h ↦ hb (g.injective (h.trans (map_one g).symm))) ⟨x, hxIB, rfl⟩)⟩
  | n + 1 => by
      obtain ⟨ihA, ihB⟩ := conjStageSeq_equivariant_aux f g n
      refine ⟨fun a x hx ↦ ?_, fun b x hx ↦ ?_⟩
      · by_cases ha : a = 1
        · subst ha; simp
        by_cases hx_prev : x ∉ layerC A B n
        · rw [conjStageSeq_succ_of_notMem f g n hx,
            conjStageSeq_succ_of_notMem f g n (widetildeRho_inl_notMem_layerC_succ n a hx_prev)]
          exact ihA a hx_prev
        push Not at hx_prev
        cases n with
        | zero =>
          rw [mem_layerC_zero_iff] at hx_prev
          rcases hx_prev with hxCA | hxCB
          · have hx_not_CB : widetildeRhoA A a x ∉ setCB := by
              rw [mem_setCB_iff]; rintro ⟨j', hj'⟩
              have hx_z : x = widetildeRhoA A a⁻¹ (widetildeRhoA A a x) := by
                rw [widetildeRhoA_mul_apply, inv_mul_cancel, widetildeRhoA_one_apply]
              exact hx (mem_layerC_succ_iff.mpr ⟨⟨false, false,
                .baseA a⁻¹ (inv_ne_one.mpr ha), j'⟩,
                (mem_compInterval_iff _ _ _).mpr ⟨_, by simpa using hj',
                  by rw [AltWord.eval_baseA, widetildeRho_inl, ← hx_z]⟩⟩)
            have hy_not1 : widetildeRho A B (Monoid.Coprod.inl a) x ∉ layerC A B 1 := by
              intro hy
              obtain ⟨⟨_, _, w', j'⟩, hc'⟩ := mem_layerC_succ_iff.mp hy
              cases w' with
              | baseA a' _ =>
                rw [mem_compInterval_iff, baseInterval_false] at hc'
                obtain ⟨z, hz, hz_eq⟩ := hc'
                simp only [AltWord.eval_baseA, widetildeRho_inl] at hz_eq
                by_cases haa' : a = a'
                · subst haa'; exact Set.disjoint_left.mp disjoint_setCA_setCB hxCA
                    (((widetildeRhoA A a).injective hz_eq.symm) ▸ (mem_setCB_iff z).mpr ⟨j', hz⟩)
                · have hx_z : x = widetildeRhoA A (a⁻¹ * a') z := by
                    have h : x = widetildeRhoA A a⁻¹ (widetildeRhoA A a x) := by
                      rw [widetildeRhoA_mul_apply, inv_mul_cancel, widetildeRhoA_one_apply]
                    rw [h, ← hz_eq, widetildeRhoA_mul_apply]
                  exact hx (mem_layerC_succ_iff.mpr ⟨⟨false, false,
                    .baseA (a⁻¹ * a') (fun h ↦ haa' (inv_mul_eq_one.mp h)), j'⟩,
                    (mem_compInterval_iff _ _ _).mpr
                      ⟨z, by simpa using hz,
                        by rw [AltWord.eval_baseA, widetildeRho_inl, ← hx_z]⟩⟩)
              | baseB b' hb' =>
                exact hx_not_CB (widetildeRho_inl (B := B) a ▸
                  compInterval_subset_side (.baseB b' hb') j' hc')
            rw [conjStageSeq_succ_of_notMem f g 0 hx, conjStageSeq_succ_of_notMem f g 0 hy_not1,
              conjStageSeq_zero, widetildeRho_inl, widetildeRho_inl,
              widetildeH0_apply, widetildeH0_apply,
              widetildeHB_eq_self_of_mem_setCA g ((widetildeHA_mem_setCA_iff f x).mpr hxCA),
              widetildeHA_conj_cancel]
            by_cases hyCA : widetildeRhoA A a x ∈ setCA
            · have hyCA' : widetildeRhoA A (f a) (widetildeHA f x) ∈ setCA := by
                rw [← widetildeHA_conj_cancel]; exact (widetildeHA_mem_setCA_iff f _).mpr hyCA
              exact widetildeHB_eq_self_of_mem_setCA g hyCA'
            · have hyIA : widetildeRhoA A a x ∈ setIA := by
                rw [← compl_setCA_eq_setIA]; exact hyCA
              have hyIB : widetildeRhoA A a x ∈ setIB := by
                rw [← compl_setCB_eq_setIB]; exact hx_not_CB
              have hfix : widetildeRhoA A (f a) (widetildeHA f x) = widetildeRhoA A a x := by
                rw [← widetildeHA_conj_cancel]
                exact widetildeHA_eq_self_of_mem_setIA f hyIA
              rw [hfix, widetildeHB_eq_self_of_mem_setIB g hyIB]
          · obtain ⟨j, hj⟩ := (mem_setCB_iff x).mp hxCB
            let c : LevelComp A B 0 := ⟨false, false, .baseA a ha, j⟩
            have hc_mem : widetildeRho A B (Monoid.Coprod.inl a) x ∈
                compInterval c.word c.shift :=
              (mem_compInterval_iff _ _ _).mpr ⟨x, by simpa [c] using hj, by simp [c]⟩
            have hc_eval : widetildeRho A B (Monoid.Coprod.inl a) x =
                widetildeRho A B c.word.eval x := by simp [c]
            rw [conjStageSeq_succ_of_mem f g 0 c hc_mem, hc_eval, localConj_eval,
              conjStageSeq_succ_of_notMem f g 0 hx, conjStageSeq_zero]
            simp only [AltWord.map_baseA, AltWord.eval_baseA, widetildeRho_inl,
              conjFactor, Bool.false_eq_true, ↓reduceIte, widetildeH0_apply,
              widetildeHA_eq_self_of_mem_setCB f hxCB]
        | succ k =>
          obtain ⟨⟨l', r', w', j'⟩, hx_c⟩ := mem_layerC_succ_iff.mp hx_prev
          cases l'
          · cases k with
            | zero =>
              cases w' with | baseA a' ha' =>
              dsimp only at hx_c
              rw [mem_compInterval_iff, baseInterval_false] at hx_c
              obtain ⟨z, hz, rfl⟩ := hx_c
              have hy_eq : widetildeRho A B (Monoid.Coprod.inl a)
                  (widetildeRho A B (AltWord.baseA a' ha').eval z) =
                  widetildeRhoA A (a * a') z := by
                simp only [AltWord.eval_baseA, widetildeRho_inl, widetildeRhoA_mul_apply]
              by_cases haa' : a * a' = 1
              · have hy_not1 : widetildeRho A B (Monoid.Coprod.inl a)
                    (widetildeRho A B (AltWord.baseA a' ha').eval z) ∉ layerC A B 1 := by
                  rw [hy_eq, haa', widetildeRhoA_one_apply]
                  intro hy
                  obtain ⟨⟨l₁, r₁, w₁, j₁⟩, hc₁⟩ := mem_layerC_succ_iff.mp hy
                  have hl₁ : l₁ = true := by
                    have hside := compInterval_subset_side w₁ j₁ hc₁
                    cases l₁
                    · exact False.elim (Set.disjoint_left.mp disjoint_setCA_setCB hside
                        ((mem_setCB_iff z).mpr ⟨j', hz⟩))
                    · rfl
                  subst hl₁
                  rw [mem_compInterval_iff] at hc₁
                  obtain ⟨z₁, hz₁, hz₁_eq⟩ := hc₁
                  refine hx (mem_layerC_succ_iff.mpr ⟨⟨false, r₁, .consA a' ha' w₁, j₁⟩,
                    (mem_compInterval_iff _ _ _).mpr ⟨z₁, by simpa using hz₁, ?_⟩⟩)
                  simp only [AltWord.eval_consA, map_mul, widetildeRho_inl, RelIso.mul_apply,
                    hz₁_eq, AltWord.eval_baseA]
                have hy_not2 : widetildeRho A B (Monoid.Coprod.inl a)
                    (widetildeRho A B (AltWord.baseA a' ha').eval z) ∉ layerC A B 2 :=
                  fun h ↦ hy_not1 (layerC_succ_subset 1 h)
                rw [conjStageSeq_succ_of_notMem f g 1 hy_not2,
                  conjStageSeq_succ_of_notMem f g 0 hy_not1, conjStageSeq_zero,
                  conjStageSeq_succ_of_notMem f g 1 hx,
                  conjStageSeq_succ_of_mem f g 0 ⟨false, false, .baseA a' ha', j'⟩
                    ((mem_compInterval_iff _ _ _).mpr ⟨z, by simp [hz], rfl⟩),
                  localConj_eval, hy_eq, haa', widetildeRhoA_one_apply, widetildeH0_apply,
                  widetildeHA_eq_self_of_mem_compCB f j' hz]
                simp only [AltWord.map_baseA, AltWord.eval_baseA, widetildeRho_inl, conjFactor,
                  Bool.false_eq_true, ↓reduceIte]
                rw [widetildeRhoA_mul_apply, ← map_mul f, haa', map_one f, widetildeRhoA_one_apply]
              · have hy_not2 : widetildeRho A B (Monoid.Coprod.inl a)
                    (widetildeRho A B (AltWord.baseA a' ha').eval z) ∉ layerC A B 2 := by
                  intro hy
                  obtain ⟨⟨l₁, r₁, w₁, j₁⟩, hc₁⟩ := mem_layerC_succ_iff.mp hy
                  have hl₁ : l₁ = false := by
                    have hside := compInterval_subset_side w₁ j₁ hc₁
                    cases l₁
                    · rfl
                    · exact False.elim (Set.disjoint_left.mp disjoint_setCA_setCB
                        (widetildeRhoA_image_setIA_subset_setCA haa'
                          ⟨z, setCB_subset_setIA ((mem_setCB_iff z).mpr ⟨j', hz⟩), hy_eq.symm⟩)
                        hside)
                  subst hl₁
                  cases w₁ with | consA a₁ _ w₁₀ =>
                  dsimp only at hc₁
                  rw [mem_compInterval_iff] at hc₁
                  obtain ⟨z₁, hz₁, hz₁_eq⟩ := hc₁
                  simp only [AltWord.eval_consA, AltWord.eval_baseA, map_mul (widetildeRho A B),
                    RelIso.mul_apply, widetildeRho_inl] at hz₁_eq
                  rw [widetildeRhoA_mul_apply] at hz₁_eq
                  obtain ⟨k₁, hk₁⟩ := compInterval_subset_single w₁₀ j₁
                  simp only [↓reduceIte] at hk₁
                  have hz₁_mem : widetildeRho A B w₁₀.eval z₁ ∈ intervalIA k₁ :=
                    compCB_subset_intervalIA k₁
                      (hk₁ ((mem_compInterval_iff _ _ _).mpr ⟨z₁, by simpa using hz₁, rfl⟩))
                  obtain ⟨ha_eq, _⟩ := eq_of_widetildeRhoA_eq_on_intervalIA
                    (compCB_subset_intervalIA j' hz) hz₁_mem hz₁_eq.symm
                  rw [ha_eq] at hz₁_eq
                  have hzu := (widetildeRhoA A a₁).injective hz₁_eq
                  refine hx (mem_layerC_succ_iff.mpr ⟨⟨false, r₁, .consA a' ha' w₁₀, j₁⟩,
                    (mem_compInterval_iff _ _ _).mpr ⟨z₁, by simpa using hz₁, ?_⟩⟩)
                  simp only [AltWord.eval_consA, map_mul, widetildeRho_inl, RelIso.mul_apply,
                    hzu, AltWord.eval_baseA]
                let cy : LevelComp A B 0 := ⟨false, false, .baseA (a * a') haa', j'⟩
                have hy_mem : widetildeRho A B (Monoid.Coprod.inl a)
                    (widetildeRho A B (AltWord.baseA a' ha').eval z) ∈
                    compInterval cy.word cy.shift :=
                  (mem_compInterval_iff _ _ _).mpr ⟨z, by simpa [cy] using hz, by simp [cy]⟩
                have hy_cy : widetildeRho A B (Monoid.Coprod.inl a)
                    (widetildeRho A B (AltWord.baseA a' ha').eval z) =
                    widetildeRho A B cy.word.eval z := by
                  rw [hy_eq]; simp only [cy, AltWord.eval_baseA, widetildeRho_inl]
                rw [conjStageSeq_succ_of_notMem f g 1 hy_not2,
                  conjStageSeq_succ_of_mem f g 0 cy hy_mem, hy_cy, localConj_eval,
                  conjStageSeq_succ_of_notMem f g 1 hx,
                  conjStageSeq_succ_of_mem f g 0 ⟨false, false, .baseA a' ha', j'⟩
                    ((mem_compInterval_iff _ _ _).mpr ⟨z, by simp [hz], rfl⟩),
                  localConj_eval]
                simp only [AltWord.map_baseA, AltWord.eval_baseA, widetildeRho_inl,
                  conjFactor, Bool.false_eq_true, ↓reduceIte]
                rw [widetildeRhoA_mul_apply, ← map_mul f]
            | succ m =>
              cases w' with | consA a' ha' w₀ =>
              dsimp only at hx_c
              rw [mem_compInterval_iff] at hx_c
              obtain ⟨z, hz, rfl⟩ := hx_c
              have hy_eq : widetildeRho A B (Monoid.Coprod.inl a)
                  (widetildeRho A B (AltWord.consA a' ha' w₀).eval z) =
                  widetildeRhoA A (a * a') (widetildeRho A B w₀.eval z) := by
                simp only [AltWord.eval_consA, map_mul (widetildeRho A B), RelIso.mul_apply,
                  widetildeRho_inl]
                rw [widetildeRhoA_mul_apply]
              by_cases haa' : a * a' = 1
              · have hy_not2 : widetildeRho A B (Monoid.Coprod.inl a)
                    (widetildeRho A B (AltWord.consA a' ha' w₀).eval z) ∉
                    layerC A B (m + 2) := by
                  rw [hy_eq, haa', widetildeRhoA_one_apply]
                  intro hy
                  obtain ⟨⟨l₁, r₁, w₁, j₁⟩, hc₁⟩ := mem_layerC_succ_iff.mp hy
                  have hl₁ : l₁ = true := by
                    have hside₁ := compInterval_subset_side w₁ j₁ hc₁
                    have hside₀ := compInterval_subset_side w₀ j'
                      ((mem_compInterval_iff _ _ _).mpr ⟨z, hz, rfl⟩)
                    simp only [↓reduceIte] at hside₀
                    cases l₁
                    · exact False.elim (Set.disjoint_left.mp disjoint_setCA_setCB hside₁ hside₀)
                    · rfl
                  subst hl₁
                  rw [mem_compInterval_iff] at hc₁
                  obtain ⟨z₁, hz₁, hz₁_eq⟩ := hc₁
                  refine hx (mem_layerC_succ_iff.mpr ⟨⟨false, r₁, .consA a' ha' w₁, j₁⟩,
                    (mem_compInterval_iff _ _ _).mpr ⟨z₁, by simpa using hz₁, ?_⟩⟩)
                  simp only [AltWord.eval_consA, map_mul, widetildeRho_inl, RelIso.mul_apply,
                    hz₁_eq]
                have hy_not3 : widetildeRho A B (Monoid.Coprod.inl a)
                    (widetildeRho A B (AltWord.consA a' ha' w₀).eval z) ∉
                    layerC A B (m + 3) :=
                  fun h ↦ hy_not2 (layerC_succ_subset (m + 2) h)
                have hy_w₀ : widetildeRho A B (Monoid.Coprod.inl a)
                    (widetildeRho A B (AltWord.consA a' ha' w₀).eval z) =
                    widetildeRho A B w₀.eval z := by
                  rw [hy_eq, haa', widetildeRhoA_one_apply]
                rw [conjStageSeq_succ_of_notMem f g (m + 2) hy_not3,
                  conjStageSeq_succ_of_notMem f g (m + 1) hy_not2,
                  conjStageSeq_succ_of_mem f g m ⟨true, r', w₀, j'⟩
                    ((mem_compInterval_iff w₀ j' _).mpr ⟨z, hz, hy_w₀.symm⟩),
                  hy_w₀, localConj_eval,
                  conjStageSeq_succ_of_notMem f g (m + 2) hx,
                  conjStageSeq_succ_of_mem f g (m + 1) ⟨false, r', .consA a' ha' w₀, j'⟩
                    ((mem_compInterval_iff _ _ _).mpr ⟨z, hz, rfl⟩),
                  localConj_eval]
                simp only [AltWord.map_consA, AltWord.eval_consA, map_mul, widetildeRho_inl,
                  RelIso.mul_apply]
                rw [widetildeRhoA_mul_apply, ← map_mul f, haa', map_one f, widetildeRhoA_one_apply]
              · have hy_not3 : widetildeRho A B (Monoid.Coprod.inl a)
                    (widetildeRho A B (AltWord.consA a' ha' w₀).eval z) ∉
                    layerC A B (m + 3) := by
                  intro hy
                  obtain ⟨⟨l₁, r₁, w₁, j₁⟩, hc₁⟩ := mem_layerC_succ_iff.mp hy
                  have hl₁ : l₁ = false := by
                    have hside₁ := compInterval_subset_side w₁ j₁ hc₁
                    have hy_mem_y : widetildeRho A B (Monoid.Coprod.inl a)
                        (widetildeRho A B (AltWord.consA a' ha' w₀).eval z) ∈
                        compInterval (.consA (a * a') haa' w₀) j' :=
                      (mem_compInterval_iff _ _ _).mpr ⟨z, hz, by
                        rw [AltWord.eval_consA, map_mul (widetildeRho A B), RelIso.mul_apply,
                          widetildeRho_inl, ← hy_eq]⟩
                    have hsidey := compInterval_subset_side (.consA (a * a') haa' w₀) j' hy_mem_y
                    simp only [Bool.false_eq_true, ↓reduceIte] at hsidey
                    cases l₁
                    · rfl
                    · exact False.elim (Set.disjoint_left.mp disjoint_setCA_setCB hsidey hside₁)
                  subst hl₁
                  cases w₁ with | consA a₁ _ w₁₀ =>
                  dsimp only at hc₁
                  rw [mem_compInterval_iff] at hc₁
                  obtain ⟨z₁, hz₁, hz₁_eq⟩ := hc₁
                  simp only [AltWord.eval_consA, map_mul (widetildeRho A B), RelIso.mul_apply,
                    widetildeRho_inl] at hz₁_eq
                  rw [widetildeRhoA_mul_apply] at hz₁_eq
                  obtain ⟨k₀, hk₀⟩ := compInterval_subset_single w₀ j'
                  obtain ⟨k₁, hk₁⟩ := compInterval_subset_single w₁₀ j₁
                  simp only [↓reduceIte] at hk₀ hk₁
                  have hz_mem : widetildeRho A B w₀.eval z ∈ intervalIA k₀ :=
                    compCB_subset_intervalIA k₀
                      (hk₀ ((mem_compInterval_iff _ _ _).mpr ⟨z, hz, rfl⟩))
                  have hz₁_mem : widetildeRho A B w₁₀.eval z₁ ∈ intervalIA k₁ :=
                    compCB_subset_intervalIA k₁
                      (hk₁ ((mem_compInterval_iff _ _ _).mpr ⟨z₁, by simpa using hz₁, rfl⟩))
                  obtain ⟨ha_eq, _⟩ :=
                    eq_of_widetildeRhoA_eq_on_intervalIA hz_mem hz₁_mem hz₁_eq.symm
                  rw [ha_eq] at hz₁_eq
                  have hzu := (widetildeRhoA A a₁).injective hz₁_eq
                  refine hx (mem_layerC_succ_iff.mpr ⟨⟨false, r₁, .consA a' ha' w₁₀, j₁⟩,
                    (mem_compInterval_iff _ _ _).mpr ⟨z₁, by simpa using hz₁, ?_⟩⟩)
                  simp only [AltWord.eval_consA, map_mul, widetildeRho_inl, RelIso.mul_apply, hzu]
                let cy : LevelComp A B (m + 1) := ⟨false, r', .consA (a * a') haa' w₀, j'⟩
                have hy_mem : widetildeRho A B (Monoid.Coprod.inl a)
                    (widetildeRho A B (AltWord.consA a' ha' w₀).eval z) ∈
                    compInterval cy.word cy.shift :=
                  (mem_compInterval_iff _ _ _).mpr ⟨z, by simpa [cy] using hz, by simp [cy]⟩
                have hy_cy : widetildeRho A B (Monoid.Coprod.inl a)
                    (widetildeRho A B (AltWord.consA a' ha' w₀).eval z) =
                    widetildeRho A B cy.word.eval z := by
                  rw [hy_eq]; dsimp only [cy]
                  rw [AltWord.eval_consA, map_mul (widetildeRho A B), RelIso.mul_apply,
                    widetildeRho_inl]
                rw [conjStageSeq_succ_of_notMem f g (m + 2) hy_not3,
                  conjStageSeq_succ_of_mem f g (m + 1) cy hy_mem, hy_cy, localConj_eval,
                  conjStageSeq_succ_of_notMem f g (m + 2) hx,
                  conjStageSeq_succ_of_mem f g (m + 1) ⟨false, r', .consA a' ha' w₀, j'⟩
                    ((mem_compInterval_iff _ _ _).mpr ⟨z, hz, rfl⟩),
                  localConj_eval]
                simp only [AltWord.map_consA, AltWord.eval_consA, map_mul, widetildeRho_inl,
                  RelIso.mul_apply]
          · dsimp only at hx_c
            let c : LevelComp A B (k + 1) := ⟨false, r', .consA a ha w', j'⟩
            rw [mem_compInterval_iff] at hx_c
            obtain ⟨z, hz, rfl⟩ := hx_c
            have hy_mem : widetildeRho A B (Monoid.Coprod.inl a) (widetildeRho A B w'.eval z) ∈
                compInterval c.word c.shift :=
              (mem_compInterval_iff _ _ _).mpr ⟨z, by simpa [c] using hz, by simp [c]⟩
            rw [conjStageSeq_succ_of_mem f g (k + 1) c hy_mem,
              conjStageSeq_succ_of_notMem f g (k + 1) hx,
              conjStageSeq_succ_of_mem f g k ⟨true, r', w', j'⟩
                ((mem_compInterval_iff _ _ _).mpr ⟨z, hz, rfl⟩),
              widetildeRho_inl, localConj_consA_eval, widetildeRho_inl, localConj_eval]
      · by_cases hb : b = 1
        · subst hb; simp
        by_cases hx_prev : x ∉ layerC A B n
        · rw [conjStageSeq_succ_of_notMem f g n hx,
            conjStageSeq_succ_of_notMem f g n (widetildeRho_inr_notMem_layerC_succ n b hx_prev)]
          exact ihB b hx_prev
        push Not at hx_prev
        cases n with
        | zero =>
          rw [mem_layerC_zero_iff] at hx_prev
          rcases hx_prev with hxCA | hxCB
          · obtain ⟨j, hj⟩ := (mem_setCA_iff x).mp hxCA
            let c : LevelComp A B 0 := ⟨true, true, .baseB b hb, j⟩
            have hc_mem : widetildeRho A B (Monoid.Coprod.inr b) x ∈
                compInterval c.word c.shift :=
              (mem_compInterval_iff _ _ _).mpr ⟨x, by simpa [c] using hj, by simp [c]⟩
            have hc_eval : widetildeRho A B (Monoid.Coprod.inr b) x =
                widetildeRho A B c.word.eval x := by simp [c]
            rw [conjStageSeq_succ_of_mem f g 0 c hc_mem, hc_eval, localConj_eval,
              conjStageSeq_succ_of_notMem f g 0 hx, conjStageSeq_zero,
              widetildeH0_def, ← widetildeHA_comm_widetildeHB]
            change widetildeRho A B ((AltWord.baseB b hb).map f g).eval (conjFactor f g true x) =
              widetildeRho A B (Monoid.Coprod.inr (g b)) (widetildeHA f (widetildeHB g x))
            simp only [AltWord.map_baseB, AltWord.eval_baseB, widetildeRho_inr, conjFactor,
              ↓reduceIte, widetildeHB_eq_self_of_mem_setCA g hxCA]
          · have hx_not_CA : widetildeRhoB B b x ∉ setCA := by
              rw [mem_setCA_iff]; rintro ⟨j', hj'⟩
              have hx_z : x = widetildeRhoB B b⁻¹ (widetildeRhoB B b x) := by
                rw [widetildeRhoB_mul_apply, inv_mul_cancel, widetildeRhoB_one_apply]
              exact hx (mem_layerC_succ_iff.mpr ⟨⟨true, true,
                .baseB b⁻¹ (inv_ne_one.mpr hb), j'⟩,
                (mem_compInterval_iff _ _ _).mpr ⟨_, by simpa using hj',
                  by rw [AltWord.eval_baseB, widetildeRho_inr, ← hx_z]⟩⟩)
            have hy_not1 : widetildeRho A B (Monoid.Coprod.inr b) x ∉ layerC A B 1 := by
              intro hy
              obtain ⟨⟨_, _, w', j'⟩, hc'⟩ := mem_layerC_succ_iff.mp hy
              cases w' with
              | baseA a' ha' =>
                exact hx_not_CA (widetildeRho_inr (A := A) b ▸
                  compInterval_subset_side (.baseA a' ha') j' hc')
              | baseB b' _ =>
                rw [mem_compInterval_iff, baseInterval_true] at hc'
                obtain ⟨z, hz, hz_eq⟩ := hc'
                simp only [AltWord.eval_baseB, widetildeRho_inr] at hz_eq
                by_cases hbb' : b = b'
                · subst hbb'; exact Set.disjoint_right.mp disjoint_setCA_setCB hxCB
                    (((widetildeRhoB B b).injective hz_eq.symm) ▸ (mem_setCA_iff z).mpr ⟨j', hz⟩)
                · have hx_z : x = widetildeRhoB B (b⁻¹ * b') z := by
                    have h : x = widetildeRhoB B b⁻¹ (widetildeRhoB B b x) := by
                      rw [widetildeRhoB_mul_apply, inv_mul_cancel, widetildeRhoB_one_apply]
                    rw [h, ← hz_eq, widetildeRhoB_mul_apply]
                  exact hx (mem_layerC_succ_iff.mpr ⟨⟨true, true,
                    .baseB (b⁻¹ * b') (fun h ↦ hbb' (inv_mul_eq_one.mp h)), j'⟩,
                    (mem_compInterval_iff _ _ _).mpr
                      ⟨z, by simpa using hz,
                        by rw [AltWord.eval_baseB, widetildeRho_inr, ← hx_z]⟩⟩)
            rw [conjStageSeq_succ_of_notMem f g 0 hx, conjStageSeq_succ_of_notMem f g 0 hy_not1,
              conjStageSeq_zero, widetildeRho_inr, widetildeRho_inr,
              widetildeH0_def, ← widetildeHA_comm_widetildeHB]
            change widetildeHA f (widetildeHB g (widetildeRhoB B b x)) =
              widetildeRhoB B (g b) (widetildeHA f (widetildeHB g x))
            rw [widetildeHA_eq_self_of_mem_setCB f ((widetildeHB_mem_setCB_iff g x).mpr hxCB),
              widetildeHB_conj_cancel]
            by_cases hyCB : widetildeRhoB B b x ∈ setCB
            · have hyCB' : widetildeRhoB B (g b) (widetildeHB g x) ∈ setCB := by
                rw [← widetildeHB_conj_cancel]; exact (widetildeHB_mem_setCB_iff g _).mpr hyCB
              exact widetildeHA_eq_self_of_mem_setCB f hyCB'
            · have hyIA : widetildeRhoB B b x ∈ setIA := by
                rw [← compl_setCA_eq_setIA]; exact hx_not_CA
              have hyIB : widetildeRhoB B b x ∈ setIB := by
                rw [← compl_setCB_eq_setIB]; exact hyCB
              have hfix : widetildeRhoB B (g b) (widetildeHB g x) = widetildeRhoB B b x := by
                rw [← widetildeHB_conj_cancel]
                exact widetildeHB_eq_self_of_mem_setIB g hyIB
              rw [hfix, widetildeHA_eq_self_of_mem_setIA f hyIA]
        | succ k =>
          obtain ⟨⟨l', r', w', j'⟩, hx_c⟩ := mem_layerC_succ_iff.mp hx_prev
          cases l'
          · dsimp only at hx_c
            let c : LevelComp A B (k + 1) := ⟨true, r', .consB b hb w', j'⟩
            rw [mem_compInterval_iff] at hx_c
            obtain ⟨z, hz, rfl⟩ := hx_c
            have hy_mem : widetildeRho A B (Monoid.Coprod.inr b) (widetildeRho A B w'.eval z) ∈
                compInterval c.word c.shift :=
              (mem_compInterval_iff _ _ _).mpr ⟨z, by simpa [c] using hz, by simp [c]⟩
            rw [conjStageSeq_succ_of_mem f g (k + 1) c hy_mem,
              conjStageSeq_succ_of_notMem f g (k + 1) hx,
              conjStageSeq_succ_of_mem f g k ⟨false, r', w', j'⟩
                ((mem_compInterval_iff _ _ _).mpr ⟨z, hz, rfl⟩),
              widetildeRho_inr, localConj_consB_eval, widetildeRho_inr, localConj_eval]
          · cases k with
            | zero =>
              cases w' with | baseB b' hb' =>
              dsimp only at hx_c
              rw [mem_compInterval_iff, baseInterval_true] at hx_c
              obtain ⟨z, hz, rfl⟩ := hx_c
              have hy_eq : widetildeRho A B (Monoid.Coprod.inr b)
                  (widetildeRho A B (AltWord.baseB b' hb').eval z) =
                  widetildeRhoB B (b * b') z := by
                simp only [AltWord.eval_baseB, widetildeRho_inr, widetildeRhoB_mul_apply]
              by_cases hbb' : b * b' = 1
              · have hy_not1 : widetildeRho A B (Monoid.Coprod.inr b)
                    (widetildeRho A B (AltWord.baseB b' hb').eval z) ∉ layerC A B 1 := by
                  rw [hy_eq, hbb', widetildeRhoB_one_apply]
                  intro hy
                  obtain ⟨⟨l₁, r₁, w₁, j₁⟩, hc₁⟩ := mem_layerC_succ_iff.mp hy
                  have hl₁ : l₁ = false := by
                    have hside := compInterval_subset_side w₁ j₁ hc₁
                    cases l₁
                    · rfl
                    · exact False.elim (Set.disjoint_left.mp disjoint_setCA_setCB
                        ((mem_setCA_iff z).mpr ⟨j', hz⟩) hside)
                  subst hl₁
                  rw [mem_compInterval_iff] at hc₁
                  obtain ⟨z₁, hz₁, hz₁_eq⟩ := hc₁
                  refine hx (mem_layerC_succ_iff.mpr ⟨⟨true, r₁, .consB b' hb' w₁, j₁⟩,
                    (mem_compInterval_iff _ _ _).mpr ⟨z₁, by simpa using hz₁, ?_⟩⟩)
                  simp only [AltWord.eval_consB, map_mul, widetildeRho_inr, RelIso.mul_apply,
                    hz₁_eq, AltWord.eval_baseB]
                have hy_not2 : widetildeRho A B (Monoid.Coprod.inr b)
                    (widetildeRho A B (AltWord.baseB b' hb').eval z) ∉ layerC A B 2 :=
                  fun h ↦ hy_not1 (layerC_succ_subset 1 h)
                rw [conjStageSeq_succ_of_notMem f g 1 hy_not2,
                  conjStageSeq_succ_of_notMem f g 0 hy_not1, conjStageSeq_zero,
                  conjStageSeq_succ_of_notMem f g 1 hx,
                  conjStageSeq_succ_of_mem f g 0 ⟨true, true, .baseB b' hb', j'⟩
                    ((mem_compInterval_iff _ _ _).mpr ⟨z, by simp [hz], rfl⟩),
                  localConj_eval, hy_eq, hbb', widetildeRhoB_one_apply, widetildeH0_def,
                  ← widetildeHA_comm_widetildeHB]
                change widetildeHA f (widetildeHB g z) = _
                rw [widetildeHB_eq_self_of_mem_compCA g j' hz]
                simp only [AltWord.map_baseB, AltWord.eval_baseB, widetildeRho_inr, conjFactor,
                  ↓reduceIte]
                rw [widetildeRhoB_mul_apply, ← map_mul g, hbb', map_one g, widetildeRhoB_one_apply]
              · have hy_not2 : widetildeRho A B (Monoid.Coprod.inr b)
                    (widetildeRho A B (AltWord.baseB b' hb').eval z) ∉ layerC A B 2 := by
                  intro hy
                  obtain ⟨⟨l₁, r₁, w₁, j₁⟩, hc₁⟩ := mem_layerC_succ_iff.mp hy
                  have hl₁ : l₁ = true := by
                    have hside := compInterval_subset_side w₁ j₁ hc₁
                    cases l₁
                    · exact False.elim (Set.disjoint_left.mp disjoint_setCA_setCB hside
                        (widetildeRhoB_image_setIB_subset_setCB hbb'
                          ⟨z, setCA_subset_setIB ((mem_setCA_iff z).mpr ⟨j', hz⟩), hy_eq.symm⟩))
                    · rfl
                  subst hl₁
                  cases w₁ with | consB b₁ _ w₁₀ =>
                  dsimp only at hc₁
                  rw [mem_compInterval_iff] at hc₁
                  obtain ⟨z₁, hz₁, hz₁_eq⟩ := hc₁
                  simp only [AltWord.eval_consB, AltWord.eval_baseB, map_mul (widetildeRho A B),
                    RelIso.mul_apply, widetildeRho_inr] at hz₁_eq
                  rw [widetildeRhoB_mul_apply] at hz₁_eq
                  obtain ⟨k₁, hk₁⟩ := compInterval_subset_single w₁₀ j₁
                  simp only [Bool.false_eq_true, ↓reduceIte] at hk₁
                  have hz₁_mem : widetildeRho A B w₁₀.eval z₁ ∈ intervalIB (k₁ - 1) :=
                    compCA_subset_intervalIB k₁
                      (hk₁ ((mem_compInterval_iff _ _ _).mpr ⟨z₁, by simpa using hz₁, rfl⟩))
                  obtain ⟨hb_eq, _⟩ := eq_of_widetildeRhoB_eq_on_intervalIB
                    (compCA_subset_intervalIB j' hz) hz₁_mem hz₁_eq.symm
                  rw [hb_eq] at hz₁_eq
                  have hzu := (widetildeRhoB B b₁).injective hz₁_eq
                  refine hx (mem_layerC_succ_iff.mpr ⟨⟨true, r₁, .consB b' hb' w₁₀, j₁⟩,
                    (mem_compInterval_iff _ _ _).mpr ⟨z₁, by simpa using hz₁, ?_⟩⟩)
                  simp only [AltWord.eval_consB, map_mul, widetildeRho_inr, RelIso.mul_apply,
                    hzu, AltWord.eval_baseB]
                let cy : LevelComp A B 0 := ⟨true, true, .baseB (b * b') hbb', j'⟩
                have hy_mem : widetildeRho A B (Monoid.Coprod.inr b)
                    (widetildeRho A B (AltWord.baseB b' hb').eval z) ∈
                    compInterval cy.word cy.shift :=
                  (mem_compInterval_iff _ _ _).mpr ⟨z, by simpa [cy] using hz, by simp [cy]⟩
                have hy_cy : widetildeRho A B (Monoid.Coprod.inr b)
                    (widetildeRho A B (AltWord.baseB b' hb').eval z) =
                    widetildeRho A B cy.word.eval z := by
                  rw [hy_eq]; simp only [cy, AltWord.eval_baseB, widetildeRho_inr]
                rw [conjStageSeq_succ_of_notMem f g 1 hy_not2,
                  conjStageSeq_succ_of_mem f g 0 cy hy_mem, hy_cy, localConj_eval,
                  conjStageSeq_succ_of_notMem f g 1 hx,
                  conjStageSeq_succ_of_mem f g 0 ⟨true, true, .baseB b' hb', j'⟩
                    ((mem_compInterval_iff _ _ _).mpr ⟨z, by simp [hz], rfl⟩),
                  localConj_eval]
                simp only [AltWord.map_baseB, AltWord.eval_baseB, widetildeRho_inr,
                  conjFactor, ↓reduceIte]
                rw [widetildeRhoB_mul_apply, ← map_mul g]
            | succ m =>
              cases w' with | consB b' hb' w₀ =>
              dsimp only at hx_c
              rw [mem_compInterval_iff] at hx_c
              obtain ⟨z, hz, rfl⟩ := hx_c
              have hy_eq : widetildeRho A B (Monoid.Coprod.inr b)
                  (widetildeRho A B (AltWord.consB b' hb' w₀).eval z) =
                  widetildeRhoB B (b * b') (widetildeRho A B w₀.eval z) := by
                simp only [AltWord.eval_consB, map_mul (widetildeRho A B), RelIso.mul_apply,
                  widetildeRho_inr]
                rw [widetildeRhoB_mul_apply]
              by_cases hbb' : b * b' = 1
              · have hy_not2 : widetildeRho A B (Monoid.Coprod.inr b)
                    (widetildeRho A B (AltWord.consB b' hb' w₀).eval z) ∉
                    layerC A B (m + 2) := by
                  rw [hy_eq, hbb', widetildeRhoB_one_apply]
                  intro hy
                  obtain ⟨⟨l₁, r₁, w₁, j₁⟩, hc₁⟩ := mem_layerC_succ_iff.mp hy
                  have hl₁ : l₁ = false := by
                    have hside₁ := compInterval_subset_side w₁ j₁ hc₁
                    have hside₀ := compInterval_subset_side w₀ j'
                      ((mem_compInterval_iff _ _ _).mpr ⟨z, hz, rfl⟩)
                    simp only [Bool.false_eq_true, ↓reduceIte] at hside₀
                    cases l₁
                    · rfl
                    · exact False.elim (Set.disjoint_left.mp disjoint_setCA_setCB hside₀ hside₁)
                  subst hl₁
                  rw [mem_compInterval_iff] at hc₁
                  obtain ⟨z₁, hz₁, hz₁_eq⟩ := hc₁
                  refine hx (mem_layerC_succ_iff.mpr ⟨⟨true, r₁, .consB b' hb' w₁, j₁⟩,
                    (mem_compInterval_iff _ _ _).mpr ⟨z₁, by simpa using hz₁, ?_⟩⟩)
                  simp only [AltWord.eval_consB, map_mul, widetildeRho_inr, RelIso.mul_apply,
                    hz₁_eq]
                have hy_not3 : widetildeRho A B (Monoid.Coprod.inr b)
                    (widetildeRho A B (AltWord.consB b' hb' w₀).eval z) ∉
                    layerC A B (m + 3) :=
                  fun h ↦ hy_not2 (layerC_succ_subset (m + 2) h)
                have hy_w₀ : widetildeRho A B (Monoid.Coprod.inr b)
                    (widetildeRho A B (AltWord.consB b' hb' w₀).eval z) =
                    widetildeRho A B w₀.eval z := by
                  rw [hy_eq, hbb', widetildeRhoB_one_apply]
                rw [conjStageSeq_succ_of_notMem f g (m + 2) hy_not3,
                  conjStageSeq_succ_of_notMem f g (m + 1) hy_not2,
                  conjStageSeq_succ_of_mem f g m ⟨false, r', w₀, j'⟩
                    ((mem_compInterval_iff w₀ j' _).mpr ⟨z, hz, hy_w₀.symm⟩),
                  hy_w₀, localConj_eval,
                  conjStageSeq_succ_of_notMem f g (m + 2) hx,
                  conjStageSeq_succ_of_mem f g (m + 1) ⟨true, r', .consB b' hb' w₀, j'⟩
                    ((mem_compInterval_iff _ _ _).mpr ⟨z, hz, rfl⟩),
                  localConj_eval]
                simp only [AltWord.map_consB, AltWord.eval_consB, map_mul, widetildeRho_inr,
                  RelIso.mul_apply]
                rw [widetildeRhoB_mul_apply, ← map_mul g, hbb', map_one g, widetildeRhoB_one_apply]
              · have hy_not3 : widetildeRho A B (Monoid.Coprod.inr b)
                    (widetildeRho A B (AltWord.consB b' hb' w₀).eval z) ∉
                    layerC A B (m + 3) := by
                  intro hy
                  obtain ⟨⟨l₁, r₁, w₁, j₁⟩, hc₁⟩ := mem_layerC_succ_iff.mp hy
                  have hl₁ : l₁ = true := by
                    have hside₁ := compInterval_subset_side w₁ j₁ hc₁
                    have hy_mem_y : widetildeRho A B (Monoid.Coprod.inr b)
                        (widetildeRho A B (AltWord.consB b' hb' w₀).eval z) ∈
                        compInterval (.consB (b * b') hbb' w₀) j' :=
                      (mem_compInterval_iff _ _ _).mpr ⟨z, hz, by
                        rw [AltWord.eval_consB, map_mul (widetildeRho A B), RelIso.mul_apply,
                          widetildeRho_inr, ← hy_eq]⟩
                    have hsidey := compInterval_subset_side (.consB (b * b') hbb' w₀) j' hy_mem_y
                    simp only [↓reduceIte] at hsidey
                    cases l₁
                    · exact False.elim (Set.disjoint_left.mp disjoint_setCA_setCB hside₁ hsidey)
                    · rfl
                  subst hl₁
                  cases w₁ with | consB b₁ _ w₁₀ =>
                  dsimp only at hc₁
                  rw [mem_compInterval_iff] at hc₁
                  obtain ⟨z₁, hz₁, hz₁_eq⟩ := hc₁
                  simp only [AltWord.eval_consB, map_mul (widetildeRho A B), RelIso.mul_apply,
                    widetildeRho_inr] at hz₁_eq
                  rw [widetildeRhoB_mul_apply] at hz₁_eq
                  obtain ⟨k₀, hk₀⟩ := compInterval_subset_single w₀ j'
                  obtain ⟨k₁, hk₁⟩ := compInterval_subset_single w₁₀ j₁
                  simp only [Bool.false_eq_true, ↓reduceIte] at hk₀ hk₁
                  have hz_mem : widetildeRho A B w₀.eval z ∈ intervalIB (k₀ - 1) :=
                    compCA_subset_intervalIB k₀
                      (hk₀ ((mem_compInterval_iff _ _ _).mpr ⟨z, hz, rfl⟩))
                  have hz₁_mem : widetildeRho A B w₁₀.eval z₁ ∈ intervalIB (k₁ - 1) :=
                    compCA_subset_intervalIB k₁
                      (hk₁ ((mem_compInterval_iff _ _ _).mpr ⟨z₁, by simpa using hz₁, rfl⟩))
                  obtain ⟨hb_eq, _⟩ :=
                    eq_of_widetildeRhoB_eq_on_intervalIB hz_mem hz₁_mem hz₁_eq.symm
                  rw [hb_eq] at hz₁_eq
                  have hzu := (widetildeRhoB B b₁).injective hz₁_eq
                  refine hx (mem_layerC_succ_iff.mpr ⟨⟨true, r₁, .consB b' hb' w₁₀, j₁⟩,
                    (mem_compInterval_iff _ _ _).mpr ⟨z₁, by simpa using hz₁, ?_⟩⟩)
                  simp only [AltWord.eval_consB, map_mul, widetildeRho_inr, RelIso.mul_apply, hzu]
                let cy : LevelComp A B (m + 1) := ⟨true, r', .consB (b * b') hbb' w₀, j'⟩
                have hy_mem : widetildeRho A B (Monoid.Coprod.inr b)
                    (widetildeRho A B (AltWord.consB b' hb' w₀).eval z) ∈
                    compInterval cy.word cy.shift :=
                  (mem_compInterval_iff _ _ _).mpr ⟨z, by simpa [cy] using hz, by simp [cy]⟩
                have hy_cy : widetildeRho A B (Monoid.Coprod.inr b)
                    (widetildeRho A B (AltWord.consB b' hb' w₀).eval z) =
                    widetildeRho A B cy.word.eval z := by
                  rw [hy_eq]; dsimp only [cy]
                  rw [AltWord.eval_consB, map_mul (widetildeRho A B), RelIso.mul_apply,
                    widetildeRho_inr]
                rw [conjStageSeq_succ_of_notMem f g (m + 2) hy_not3,
                  conjStageSeq_succ_of_mem f g (m + 1) cy hy_mem, hy_cy, localConj_eval,
                  conjStageSeq_succ_of_notMem f g (m + 2) hx,
                  conjStageSeq_succ_of_mem f g (m + 1) ⟨true, r', .consB b' hb' w₀, j'⟩
                    ((mem_compInterval_iff _ _ _).mpr ⟨z, hz, rfl⟩),
                  localConj_eval]
                simp only [AltWord.map_consB, AltWord.eval_consB, map_mul, widetildeRho_inr,
                  RelIso.mul_apply]

end Stages

end PatchAndStages

/-! ### Uniform limit conjugacy and proof of Lemma 3.12 -/

section UniformLimitAndMain

variable {A B : Type*} [Group A] [Countable A] [LinearOrder A] [MulLeftStrictMono A]
  [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B]

private lemma conjStageSeq_cauchy (f : A ≃*o A) (g : B ≃*o B) (x : ℝ) :
    CauchySeq (fun n ↦ conjStageSeq f g n x) :=
  cauchySeq_of_le_geometric (1 / 3 : ℝ) ((2 / 5 : ℝ) * (1 / 3)) (by norm_num) fun n ↦ by
    simpa [Real.dist_eq, abs_sub_comm, pow_succ', mul_assoc] using conjStageSeq_step_bound f g n x

private lemma conjStageSeq_symm_cauchy (f : A ≃*o A) (g : B ≃*o B) (y : ℝ) :
    CauchySeq (fun n ↦ (conjStageSeq f g n).symm y) :=
  cauchySeq_of_le_geometric (1 / 3 : ℝ) ((2 / 5 : ℝ) * (1 / 3)) (by norm_num) fun n ↦ by
    simpa [Real.dist_eq, abs_sub_comm, pow_succ', mul_assoc] using
      conjStageSeq_symm_step_bound f g n y

private noncomputable def conjLimitFun (f : A ≃*o A) (g : B ≃*o B) (x : ℝ) : ℝ :=
  limUnder atTop (fun n ↦ conjStageSeq f g n x)

private noncomputable def conjLimitInvFun (f : A ≃*o A) (g : B ≃*o B) (y : ℝ) : ℝ :=
  limUnder atTop (fun n ↦ (conjStageSeq f g n).symm y)

private lemma tendsto_conjStageSeq (f : A ≃*o A) (g : B ≃*o B) (x : ℝ) :
    Tendsto (fun n ↦ conjStageSeq f g n x) atTop (𝓝 (conjLimitFun f g x)) := by
  obtain ⟨_, h⟩ := cauchySeq_tendsto_of_complete (conjStageSeq_cauchy f g x)
  rw [conjLimitFun, h.limUnder_eq]
  exact h

private lemma tendsto_conjStageSeq_symm (f : A ≃*o A) (g : B ≃*o B) (y : ℝ) :
    Tendsto (fun n ↦ (conjStageSeq f g n).symm y) atTop (𝓝 (conjLimitInvFun f g y)) := by
  obtain ⟨_, h⟩ := cauchySeq_tendsto_of_complete (conjStageSeq_symm_cauchy f g y)
  rw [conjLimitInvFun, h.limUnder_eq]
  exact h

private lemma tendstoUniformly_conjStageSeq (f : A ≃*o A) (g : B ≃*o B) :
    TendstoUniformly (fun n x ↦ conjStageSeq f g n x) (conjLimitFun f g) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hlt : (1 / 3 : ℝ) < 1 := by norm_num
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (by norm_num : (0 : ℝ) < 1 / 5)) hlt
  refine eventually_atTop.mpr ⟨N, fun n hn x ↦ ?_⟩
  have hle := dist_le_of_le_geometric_of_tendsto (1 / 3 : ℝ) ((2 / 5 : ℝ) * (1 / 3)) (by norm_num)
    (fun k ↦ by simpa [Real.dist_eq, abs_sub_comm, pow_succ', mul_assoc] using
      conjStageSeq_step_bound f g k x)
    (tendsto_conjStageSeq f g x) n
  have hpow : (1 / 3 : ℝ) ^ n ≤ (1 / 3) ^ N := pow_le_pow_of_le_one (by norm_num) hlt.le hn
  have hbound : (2 / 5 : ℝ) * (1 / 3) * (1 / 3) ^ n / (1 - 1 / 3) = (1 / 5) * (1 / 3) ^ n := by ring
  rw [dist_comm, hbound] at hle
  linarith [(lt_div_iff₀' (by norm_num : (0 : ℝ) < 1 / 5)).mp hN,
    mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 1 / 5)]

private lemma tendstoUniformly_conjStageSeq_symm (f : A ≃*o A) (g : B ≃*o B) :
    TendstoUniformly (fun n y ↦ (conjStageSeq f g n).symm y) (conjLimitInvFun f g) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hlt : (1 / 3 : ℝ) < 1 := by norm_num
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (by norm_num : (0 : ℝ) < 1 / 5)) hlt
  refine eventually_atTop.mpr ⟨N, fun n hn y ↦ ?_⟩
  have hle := dist_le_of_le_geometric_of_tendsto (1 / 3 : ℝ) ((2 / 5 : ℝ) * (1 / 3)) (by norm_num)
    (fun k ↦ by simpa [Real.dist_eq, abs_sub_comm, pow_succ', mul_assoc] using
      conjStageSeq_symm_step_bound f g k y)
    (tendsto_conjStageSeq_symm f g y) n
  have hpow : (1 / 3 : ℝ) ^ n ≤ (1 / 3) ^ N := pow_le_pow_of_le_one (by norm_num) hlt.le hn
  have hbound : (2 / 5 : ℝ) * (1 / 3) * (1 / 3) ^ n / (1 - 1 / 3) = (1 / 5) * (1 / 3) ^ n := by ring
  rw [dist_comm, hbound] at hle
  linarith [(lt_div_iff₀' (by norm_num : (0 : ℝ) < 1 / 5)).mp hN,
    mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 1 / 5)]

private lemma continuous_conjLimitFun (f : A ≃*o A) (g : B ≃*o B) :
    Continuous (conjLimitFun f g) :=
  (tendstoUniformly_conjStageSeq f g).continuous
    (Eventually.of_forall fun n ↦ (conjStageSeq f g n).continuous).frequently

private lemma continuous_conjLimitInvFun (f : A ≃*o A) (g : B ≃*o B) :
    Continuous (conjLimitInvFun f g) :=
  (tendstoUniformly_conjStageSeq_symm f g).continuous
    (Eventually.of_forall fun n ↦ (conjStageSeq f g n).symm.continuous).frequently

private lemma conjLimitFun_left_inv (f : A ≃*o A) (g : B ≃*o B) (x : ℝ) :
    conjLimitInvFun f g (conjLimitFun f g x) = x := by
  have hcomp : Tendsto (fun n ↦ (conjStageSeq f g n).symm (conjStageSeq f g n x)) atTop
      (𝓝 (conjLimitInvFun f g (conjLimitFun f g x))) :=
    (tendstoUniformly_conjStageSeq_symm f g).tendsto_comp
      (continuous_conjLimitInvFun f g).continuousAt (tendsto_conjStageSeq f g x)
  have hid : (fun n ↦ (conjStageSeq f g n).symm (conjStageSeq f g n x)) = fun _ ↦ x :=
    funext fun n ↦ (conjStageSeq f g n).symm_apply_apply x
  rw [hid] at hcomp
  exact tendsto_nhds_unique hcomp tendsto_const_nhds

private lemma conjLimitFun_right_inv (f : A ≃*o A) (g : B ≃*o B) (y : ℝ) :
    conjLimitFun f g (conjLimitInvFun f g y) = y := by
  have hcomp : Tendsto (fun n ↦ conjStageSeq f g n ((conjStageSeq f g n).symm y)) atTop
      (𝓝 (conjLimitFun f g (conjLimitInvFun f g y))) :=
    (tendstoUniformly_conjStageSeq f g).tendsto_comp
      (continuous_conjLimitFun f g).continuousAt (tendsto_conjStageSeq_symm f g y)
  have hid : (fun n ↦ conjStageSeq f g n ((conjStageSeq f g n).symm y)) = fun _ ↦ y :=
    funext fun n ↦ (conjStageSeq f g n).apply_symm_apply y
  rw [hid] at hcomp
  exact tendsto_nhds_unique hcomp tendsto_const_nhds

private lemma conjLimitFun_strictMono (f : A ≃*o A) (g : B ≃*o B) :
    StrictMono (conjLimitFun f g) := by
  have hmono : Monotone (conjLimitFun f g) := fun x y hxy ↦
    le_of_tendsto_of_tendsto (tendsto_conjStageSeq f g x) (tendsto_conjStageSeq f g y)
      (Eventually.of_forall fun n ↦ (conjStageSeq f g n).monotone hxy)
  exact hmono.strictMono_of_injective (LeftInverse.injective (conjLimitFun_left_inv f g))

/-- The limiting order-preserving homeomorphism `ℝ ≃o ℝ` conjugating `widetildeRho A B` to
`widetildeRho A B ∘ (f ∗ g)`. -/
noncomputable def widetildeRhoConj (f : A ≃*o A) (g : B ≃*o B) : ℝ ≃o ℝ where
  toFun := conjLimitFun f g
  invFun := conjLimitInvFun f g
  left_inv := conjLimitFun_left_inv f g
  right_inv := conjLimitFun_right_inv f g
  map_rel_iff' := (conjLimitFun_strictMono f g).le_iff_le

private lemma tendsto_conjStageSeq_widetildeRhoConj (f : A ≃*o A) (g : B ≃*o B) (x : ℝ) :
    Tendsto (fun n ↦ conjStageSeq f g n x) atTop (𝓝 (widetildeRhoConj f g x)) :=
  tendsto_conjStageSeq f g x

/-- Pointwise fixing of `(1/2)ℤ`: `widetildeRhoConj f g ((k : ℝ) / 2) = (k : ℝ) / 2`. -/
theorem widetildeRhoConj_apply_half_int (f : A ≃*o A) (g : B ≃*o B) (k : ℤ) :
    widetildeRhoConj f g ((k : ℝ) / 2) = (k : ℝ) / 2 :=
  tendsto_nhds_unique (tendsto_conjStageSeq_widetildeRhoConj f g ((k : ℝ) / 2))
    (by simp only [conjStageSeq_apply_half_int]; exact tendsto_const_nhds)

/-- Pointwise fixing of `ℤ`: `widetildeRhoConj f g j = j`. -/
@[simp] theorem widetildeRhoConj_apply_int (f : A ≃*o A) (g : B ≃*o B) (j : ℤ) :
    widetildeRhoConj f g j = j := by
  simpa using widetildeRhoConj_apply_half_int f g (2 * j)

/-- Pointwise fixing of `0`. -/
@[simp] theorem widetildeRhoConj_apply_zero (f : A ≃*o A) (g : B ≃*o B) :
    widetildeRhoConj f g 0 = 0 := by
  simpa using widetildeRhoConj_apply_int f g 0

/-- Pointwise fixing of `1/2`. -/
theorem widetildeRhoConj_apply_one_half (f : A ≃*o A) (g : B ≃*o B) :
    widetildeRhoConj f g (1 / 2) = 1 / 2 := by
  simpa using widetildeRhoConj_apply_half_int f g 1

/-- `widetildeRhoConj f g` fixes `setI` pointwise. -/
theorem widetildeRhoConj_eq_self_of_mem_setI (f : A ≃*o A) (g : B ≃*o B) {x : ℝ}
    (hx : x ∈ setI) : widetildeRhoConj f g x = x :=
  tendsto_nhds_unique (tendsto_conjStageSeq_widetildeRhoConj f g x)
    (by simp only [conjStageSeq_eq_self_of_mem_setI f g _ hx]; exact tendsto_const_nhds)

private lemma dense_compl_layers : Dense (⋃ n : ℕ, (layerC A B n)ᶜ) := by
  rw [dense_iff_inter_open]
  intro U hU ⟨x, hxU⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  have hlt : (1 / 3 : ℝ) < 1 := by norm_num
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε (by norm_num : (0 : ℝ) < 2 / 5)) hlt
  have hdiam_lt : (2 / 5 : ℝ) * (1 / 3) ^ (n + 1) < ε := by
    have hpow : (1 / 3 : ℝ) ^ (n + 1) ≤ (1 / 3) ^ n := by
      rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) (by norm_num)
    linarith [(lt_div_iff₀' (by norm_num : (0 : ℝ) < 2 / 5)).mp hn,
      mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 2 / 5)]
  by_cases hx_mem : x ∈ layerC A B (n + 1)
  · obtain ⟨c, hc⟩ := mem_layerC_succ_iff.mp hx_mem
    let p : ℝ := if c.r then (c.shift : ℝ) else (c.shift : ℝ) + 1 / 2
    have hp_base : p ∈ baseInterval c.r c.shift := by
      cases hr : c.r
      · simp only [p, hr, Bool.false_eq_true, ↓reduceIte, baseInterval_false, mem_compCB_iff]
        exact ⟨by linarith, by linarith⟩
      · simp only [p, hr, ↓reduceIte, baseInterval_true, mem_compCA_iff]
        exact ⟨by linarith, by linarith⟩
    have hp_half : p = ((if c.r then 2 * c.shift else 2 * c.shift + 1 : ℤ) : ℝ) / 2 := by
      cases hr : c.r <;> simp only [p, hr] <;> push_cast <;> ring
    have hp_not1 : p ∉ layerC A B 1 := hp_half ▸ half_int_notMem_layerC_succ 0 _
    let y : ℝ := widetildeRho A B c.word.eval p
    have hy_comp : y ∈ compInterval c.word c.shift :=
      (mem_compInterval_iff _ _ _).mpr ⟨p, hp_base, rfl⟩
    rw [compInterval_eq_Icc] at hc hy_comp
    have hy_ball : y ∈ Metric.ball x ε := Metric.mem_ball.mpr (by
      have hlen := compRight_sub_compLeft_le c.word c.shift
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hc.2, hy_comp.1], by linarith [hc.1, hy_comp.2]⟩)
    exact ⟨y, hball hy_ball,
      Set.mem_iUnion.mpr ⟨1 + (n + 1), widetildeRho_notMem_layerC_add c.word hp_not1⟩⟩
  · exact ⟨x, hxU, Set.mem_iUnion.mpr ⟨n + 1, hx_mem⟩⟩

private lemma widetildeRhoConj_conj_gen (f : A ≃*o A) (g : B ≃*o B) :
    (∀ (a : A) (x : ℝ), widetildeRhoConj f g (widetildeRho A B (Monoid.Coprod.inl a) x) =
      widetildeRho A B (Monoid.Coprod.inl (f a)) (widetildeRhoConj f g x)) ∧
    (∀ (b : B) (x : ℝ), widetildeRhoConj f g (widetildeRho A B (Monoid.Coprod.inr b) x) =
      widetildeRho A B (Monoid.Coprod.inr (g b)) (widetildeRhoConj f g x)) := by
  refine ⟨fun a x ↦ ?_, fun b x ↦ ?_⟩
  · have hfun : (fun t ↦ widetildeRhoConj f g (widetildeRho A B (Monoid.Coprod.inl a) t)) =
        (fun t ↦ widetildeRho A B (Monoid.Coprod.inl (f a)) (widetildeRhoConj f g t)) := by
      refine Continuous.ext_on (dense_compl_layers (A := A) (B := B))
        ((widetildeRhoConj f g).continuous.comp (widetildeRho A B (Monoid.Coprod.inl a)).continuous)
        ((widetildeRho A B (Monoid.Coprod.inl (f a))).continuous.comp
          (widetildeRhoConj f g).continuous)
        fun t ht ↦ ?_
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ht
      have hL : Tendsto (fun n ↦ conjStageSeq f g n (widetildeRho A B (Monoid.Coprod.inl a) t))
          atTop (𝓝 (widetildeRhoConj f g (widetildeRho A B (Monoid.Coprod.inl a) t))) :=
        tendsto_conjStageSeq_widetildeRhoConj f g _
      have hR : Tendsto (fun n ↦ widetildeRho A B (Monoid.Coprod.inl (f a)) (conjStageSeq f g n t))
          atTop (𝓝 (widetildeRho A B (Monoid.Coprod.inl (f a)) (widetildeRhoConj f g t))) :=
        ((widetildeRho A B (Monoid.Coprod.inl (f a))).continuous.tendsto _).comp
          (tendsto_conjStageSeq_widetildeRhoConj f g t)
      have hev : ∀ᶠ n in atTop, conjStageSeq f g n (widetildeRho A B (Monoid.Coprod.inl a) t) =
          widetildeRho A B (Monoid.Coprod.inl (f a)) (conjStageSeq f g n t) :=
        eventually_atTop.mpr ⟨m, fun n hn ↦
          (conjStageSeq_equivariant_aux f g n).1 a fun h ↦ hm (layerC_antitone hn h)⟩
      exact tendsto_nhds_unique hL (hR.congr' (hev.mono fun _ h ↦ h.symm))
    exact congrFun hfun x
  · have hfun : (fun t ↦ widetildeRhoConj f g (widetildeRho A B (Monoid.Coprod.inr b) t)) =
        (fun t ↦ widetildeRho A B (Monoid.Coprod.inr (g b)) (widetildeRhoConj f g t)) := by
      refine Continuous.ext_on (dense_compl_layers (A := A) (B := B))
        ((widetildeRhoConj f g).continuous.comp (widetildeRho A B (Monoid.Coprod.inr b)).continuous)
        ((widetildeRho A B (Monoid.Coprod.inr (g b))).continuous.comp
          (widetildeRhoConj f g).continuous)
        fun t ht ↦ ?_
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ht
      have hL : Tendsto (fun n ↦ conjStageSeq f g n (widetildeRho A B (Monoid.Coprod.inr b) t))
          atTop (𝓝 (widetildeRhoConj f g (widetildeRho A B (Monoid.Coprod.inr b) t))) :=
        tendsto_conjStageSeq_widetildeRhoConj f g _
      have hR : Tendsto (fun n ↦ widetildeRho A B (Monoid.Coprod.inr (g b)) (conjStageSeq f g n t))
          atTop (𝓝 (widetildeRho A B (Monoid.Coprod.inr (g b)) (widetildeRhoConj f g t))) :=
        ((widetildeRho A B (Monoid.Coprod.inr (g b))).continuous.tendsto _).comp
          (tendsto_conjStageSeq_widetildeRhoConj f g t)
      have hev : ∀ᶠ n in atTop, conjStageSeq f g n (widetildeRho A B (Monoid.Coprod.inr b) t) =
          widetildeRho A B (Monoid.Coprod.inr (g b)) (conjStageSeq f g n t) :=
        eventually_atTop.mpr ⟨m, fun n hn ↦
          (conjStageSeq_equivariant_aux f g n).2 b fun h ↦ hm (layerC_antitone hn h)⟩
      exact tendsto_nhds_unique hL (hR.congr' (hev.mono fun _ h ↦ h.symm))
    exact congrFun hfun x

/-- **Lemma 3.12 (`\label{lem functor}`, applied equivariance form)**: for all `w : A ∗ B` and
`x : ℝ`, `widetildeRhoConj f g (widetildeRho A B w x)` equals
`widetildeRho A B (f ∗ g w) (widetildeRhoConj f g x)`. -/
theorem widetildeRhoConj_conj_apply (f : A ≃*o A) (g : B ≃*o B) (w : A ∗ B) (x : ℝ) :
    widetildeRhoConj f g (widetildeRho A B w x) =
      widetildeRho A B (MulEquiv.coprodCongr (f : A ≃* A) (g : B ≃* B) w)
        (widetildeRhoConj f g x) := by
  have hhom : widetildeRhoConj f g * widetildeRho A B w * (widetildeRhoConj f g).symm =
      widetildeRho A B (MulEquiv.coprodCongr (f : A ≃* A) (g : B ≃* B) w) := by
    have hconjHom :
        (MonoidHom.comp (MulAut.conj (widetildeRhoConj f g)).toMonoidHom (widetildeRho A B) :
          A ∗ B →* (ℝ ≃o ℝ)) =
        (widetildeRho A B).comp
          (MulEquiv.coprodCongr (f : A ≃* A) (g : B ≃* B)).toMonoidHom := by
      refine Monoid.Coprod.hom_ext ?_ ?_
      · ext a y
        change (widetildeRhoConj f g * widetildeRho A B (Monoid.Coprod.inl a) *
          (widetildeRhoConj f g).symm) y = widetildeRho A B (Monoid.Coprod.inl (f a)) y
        rw [RelIso.mul_apply, RelIso.mul_apply, (widetildeRhoConj_conj_gen f g).1 a,
          (widetildeRhoConj f g).apply_symm_apply]
      · ext b y
        change (widetildeRhoConj f g * widetildeRho A B (Monoid.Coprod.inr b) *
          (widetildeRhoConj f g).symm) y = widetildeRho A B (Monoid.Coprod.inr (g b)) y
        rw [RelIso.mul_apply, RelIso.mul_apply, (widetildeRhoConj_conj_gen f g).2 b,
          (widetildeRhoConj f g).apply_symm_apply]
    exact DFunLike.congr_fun hconjHom w
  have h1 := DFunLike.congr_fun hhom (widetildeRhoConj f g x)
  change widetildeRhoConj f g (widetildeRho A B w ((widetildeRhoConj f g).symm
    (widetildeRhoConj f g x))) = _ at h1
  rwa [(widetildeRhoConj f g).symm_apply_apply] at h1

/-- **Lemma 3.12 (`\label{lem functor}`, conjugated form)**: for all `w : A ∗ B` and `x : ℝ`,
`widetildeRhoConj f g (widetildeRho A B w ((widetildeRhoConj f g).symm x))` equals
`widetildeRho A B (f ∗ g w) x`. -/
theorem widetildeRhoConj_conj (f : A ≃*o A) (g : B ≃*o B) (w : A ∗ B) (x : ℝ) :
    widetildeRhoConj f g (widetildeRho A B w ((widetildeRhoConj f g).symm x)) =
      widetildeRho A B (MulEquiv.coprodCongr (f : A ≃* A) (g : B ≃* B) w) x := by
  rw [widetildeRhoConj_conj_apply, (widetildeRhoConj f g).apply_symm_apply]

/-- **Lemma 3.12 (`\label{lem functor}`, existential order-isomorphism form)**: there exists
`h : ℝ ≃o ℝ` fixing `(1/2)ℤ` pointwise and conjugating `widetildeRho A B` to
`widetildeRho A B ∘ (f ∗ g)`. -/
theorem exists_orderIso_conj_widetildeRho (f : A ≃*o A) (g : B ≃*o B) :
    ∃ h : ℝ ≃o ℝ, (∀ k : ℤ, h ((k : ℝ) / 2) = (k : ℝ) / 2) ∧
      ∀ (w : A ∗ B) (x : ℝ), h (widetildeRho A B w (h.symm x)) =
        widetildeRho A B (MulEquiv.coprodCongr (f : A ≃* A) (g : B ≃* B) w) x :=
  ⟨widetildeRhoConj f g, widetildeRhoConj_apply_half_int f g, widetildeRhoConj_conj f g⟩

/-- **Lemma 3.12 (`\label{lem functor}`, homeomorphism form)**: there exists a strictly
increasing homeomorphism `h : ℝ ≃ₜ ℝ` fixing `(1/2)ℤ` pointwise and conjugating
`widetildeRho A B` to `widetildeRho A B ∘ (f ∗ g)`. -/
theorem exists_homeomorph_conj_widetildeRho (f : A ≃*o A) (g : B ≃*o B) :
    ∃ h : ℝ ≃ₜ ℝ, StrictMono h ∧ (∀ k : ℤ, h ((k : ℝ) / 2) = (k : ℝ) / 2) ∧
      ∀ (w : A ∗ B) (x : ℝ), h (widetildeRho A B w (h.symm x)) =
        widetildeRho A B (MulEquiv.coprodCongr (f : A ≃* A) (g : B ≃* B) w) x :=
  ⟨(widetildeRhoConj f g).toHomeomorph, (widetildeRhoConj f g).strictMono,
    widetildeRhoConj_apply_half_int f g, widetildeRhoConj_conj f g⟩

end UniformLimitAndMain

end Papers.arxiv_2606_13838

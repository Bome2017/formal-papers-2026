module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Alderson, "On the Maximality of
   Additive Codes", arXiv:2607.22297 (v1), https://arxiv.org/abs/2607.22297. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.LinearSet.AffineDirectionLine
public import Papers.arxiv_2607_22297.AdditiveExtension

import PaperLib.LinearAlgebra.LinearSet.Basic
import PaperLib.LinearAlgebra.LinearSet.BlockingSet
import PaperLib.LinearAlgebra.Projectivization.Subspace
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Extendability and Maximality for Small Additive Parameters

This module formalizes Section 4 (`\label{sec:93}`) of Alderson (`arXiv:2607.22297v1`) under
standard Lean axioms:

1. **Ternary direction lemma (`lem:dir9`)**: every $9$-point subset of $\mathrm{AG}(4, 3)$
   determines all projective points of some line in $\mathrm{PG}(3, 3)$, proved by ruling out
   $4$-point planar configurations (hence $3$-secants and parallel $2$-secants) and applying the
   Bose–Burton $2$-blocking set lower bound (`13 > 40 - 36`).
2. **Ternary extension and maximality (`thm:93`, `cor:93max`)**: transfer of
   `hasDirectionLineProperty_zmod_three_fin_four` to arbitrary $4$-dimensional spaces over fields
   of order $3$, equivalence of extendability and additive extendability for additive
   $(n, 2, d)_{9/3}$-codes (generalizing `thm:93` beyond nondegenerate codes), and the four-way
   maximality TFAE characterization.
3. **Quaternary binary extension and maximality (`prop:42max`)**: transfer of
   `Projectivization.hasDirectionLineProperty_zmod_two_fin_four` to fields of order $2$,
   equivalence of extendability and additive extendability for additive $(n, 2, d)_{4/2}$-codes,
   and the four-way maximality TFAE characterization.

## Main declarations

* `hasDirectionLineProperty_zmod_three_fin_four`
* `exists_line_subset_affineDirectionSet_fin_four_zmod_three`
* `hasDirectionLineProperty_of_card_eq_three`
* `isExtendable_iff_isAdditivelyExtendable_nine_three`
* `isMaximal_tfae_nine_three`
* `hasDirectionLineProperty_of_card_eq_two`
* `exists_line_subset_affineDirectionSet_fin_four_zmod_two`
* `isExtendable_iff_isAdditivelyExtendable_four_two`
* `isMaximal_tfae_four_two`

## Source correspondence

Citing `Additive-Extensions-Arxiv.tex` (`arXiv:2607.22297v1`):

* Lemma `\label{lem:dir9}`: `hasDirectionLineProperty_zmod_three_fin_four`,
  `exists_line_subset_affineDirectionSet_fin_four_zmod_three`.
* Theorem `\label{thm:93}`: `hasDirectionLineProperty_of_card_eq_three`,
  `isExtendable_iff_isAdditivelyExtendable_nine_three`.
* Corollary `\label{cor:93max}`: `isMaximal_tfae_nine_three`.
* Remark on $\mathrm{GF}(2)$ and Proposition `\label{prop:42max}`:
  `hasDirectionLineProperty_of_card_eq_two`,
  `exists_line_subset_affineDirectionSet_fin_four_zmod_two`,
  `isExtendable_iff_isAdditivelyExtendable_four_two`, `isMaximal_tfae_four_two`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_22297

open scoped LinearAlgebra.Projectivization

/-! ### 1. The Ternary Direction Lemma (`lem:dir9`) -/

section TernaryDirectionLemma

private lemma exists_submodule_le_finrank_eq {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {U : Submodule F V} {t : ℕ}
    (ht : t ≤ Module.finrank F U) :
    ∃ W : Submodule F V, W ≤ U ∧ Module.finrank F W = t := by
  let bU := Module.finBasis F U
  let f : Fin t → U := fun i ↦ bU ⟨i.1, Nat.lt_of_lt_of_le i.2 ht⟩
  have hli : LinearIndependent F f :=
    bU.linearIndependent.comp (fun i : Fin t ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 ht⟩)
      fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
  let W₀ : Submodule F U := Submodule.span F (Set.range f)
  refine ⟨Submodule.map U.subtype W₀, Submodule.map_subtype_le U W₀, ?_⟩
  rw [Submodule.finrank_map_subtype_eq, finrank_span_eq_card hli, Fintype.card_fin]

private lemma exists_submodule_ge_finrank_eq {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {W : Submodule F V} {t : ℕ}
    (hlo : Module.finrank F W ≤ t) (hhi : t ≤ Module.finrank F V) :
    ∃ A : Submodule F V, W ≤ A ∧ Module.finrank F A = t := by
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl W
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W U
  rw [hU.sup_eq_top, hU.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hsum
  obtain ⟨U', hU'U, hU'dim⟩ := exists_submodule_le_finrank_eq (U := U) (t := t - Module.finrank F W)
    (by omega)
  refine ⟨W ⊔ U', le_sup_left, ?_⟩
  have hinf : W ⊓ U' = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_left W hU'U).trans hU.inf_eq_bot.le)
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq W U'
  rw [hinf, finrank_bot, add_zero, hU'dim] at hadd
  omega

private lemma finrank_span_pair_le_two {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (u v : V) :
    Module.finrank F (Submodule.span F ({u, v} : Set V)) ≤ 2 := by
  classical
  exact (finrank_span_le_card ({u, v} : Set V)).trans (by simpa using Finset.card_le_two)

private lemma affine_plane_ncard_ge_four_subset_affineDirectionSet
    {T : Set (Fin 4 → ZMod 3)} {v₀ : Fin 4 → ZMod 3}
    {A : Submodule (ZMod 3) (Fin 4 → ZMod 3)}
    (hA : Module.finrank (ZMod 3) A = 2)
    (hT : 4 ≤ (T ∩ {x | x - v₀ ∈ A}).ncard) :
    (A.projectivization : Set (ℙ (ZMod 3) (Fin 4 → ZMod 3))) ⊆
      Projectivization.affineDirectionSet (ZMod 3) T := by
  classical
  intro P hP
  induction P using Projectivization.ind with | h u hu =>
  have huA : u ∈ A := (Submodule.mk_mem_projectivization_iff A hu).mp hP
  let uA : A := ⟨u, huA⟩
  have huA0 : uA ≠ 0 := fun h ↦ hu (congrArg Subtype.val h)
  let L : Submodule (ZMod 3) A := Submodule.span (ZMod 3) {uA}
  have hLdim : Module.finrank (ZMod 3) L = 1 := finrank_span_singleton huA0
  have hsum := Submodule.finrank_quotient_add_finrank L
  have hQdim : Module.finrank (ZMod 3) (A ⧸ L) = 1 := by omega
  have _ : Finite (A ⧸ L) := Module.finite_of_finite (ZMod 3)
  let _ : Fintype (A ⧸ L) := Fintype.ofFinite (A ⧸ L)
  have hcardQ : Fintype.card (A ⧸ L) = 3 := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 3) (V := A ⧸ L),
      hQdim, Nat.card_zmod, pow_one]
  let S : Set (Fin 4 → ZMod 3) := T ∩ {x | x - v₀ ∈ A}
  let _ : Fintype S := Fintype.ofFinite S
  have hcardS : 4 ≤ Fintype.card S := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hT
  let f : S → A ⧸ L := fun x ↦ L.mkQ ⟨x.1 - v₀, x.2.2⟩
  obtain ⟨x, y, hxy, hfx⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by omega)
  have hxy_ne : x.1 - y.1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ hxy (Subtype.ext h))
  have hdiffL : (⟨x.1 - v₀, x.2.2⟩ : A) - ⟨y.1 - v₀, y.2.2⟩ ∈ L := by
    rw [← Submodule.ker_mkQ L, LinearMap.mem_ker, map_sub]
    exact sub_eq_zero.mpr hfx
  rw [Submodule.mem_span_singleton] at hdiffL
  obtain ⟨c, hc⟩ := hdiffL
  have hc_vec : c • u = x.1 - y.1 := by
    have hv := congrArg Subtype.val hc
    simpa [uA, sub_sub_sub_cancel_right] using hv
  have hmk : Projectivization.mk (ZMod 3) (x.1 - y.1) hxy_ne = Projectivization.mk (ZMod 3) u hu :=
    (Projectivization.mk_eq_mk_iff' (ZMod 3) (x.1 - y.1) u hxy_ne hu).mpr ⟨c, hc_vec⟩
  exact ⟨x.1, x.2.1, y.1, y.2.1, hxy_ne, hmk⟩

private lemma not_four_points_in_affine_plane_of_no_dir_line
    {T : Set (Fin 4 → ZMod 3)}
    (hno : ∀ L : Projectivization.Subspace (ZMod 3) (Fin 4 → ZMod 3),
      Module.finrank (ZMod 3) L.submodule = 2 →
        ¬ (L : Set (ℙ (ZMod 3) (Fin 4 → ZMod 3))) ⊆
          Projectivization.affineDirectionSet (ZMod 3) T)
    (v₀ : Fin 4 → ZMod 3) {W : Submodule (ZMod 3) (Fin 4 → ZMod 3)}
    (hW : Module.finrank (ZMod 3) W ≤ 2) :
    (T ∩ {x | x - v₀ ∈ W}).ncard ≤ 3 := by
  by_contra hfour
  have hhi : 2 ≤ Module.finrank (ZMod 3) (Fin 4 → ZMod 3) := by
    rw [Module.finrank_fin_fun]; omega
  obtain ⟨A, hWA, hAdim⟩ := exists_submodule_ge_finrank_eq hW hhi
  have hA4 : 4 ≤ (T ∩ {x | x - v₀ ∈ A}).ncard :=
    (by omega : 4 ≤ (T ∩ {x | x - v₀ ∈ W}).ncard).trans
      (Set.ncard_le_ncard (fun x ⟨hxT, hxW⟩ ↦ ⟨hxT, hWA hxW⟩) (Set.toFinite _))
  exact hno A.projectivization
    (by rw [Projectivization.Subspace.submodule.apply_symm_apply, hAdim])
    (affine_plane_ncard_ge_four_subset_affineDirectionSet hAdim hA4)

private lemma not_collinear_three_of_no_dir_line
    {T : Set (Fin 4 → ZMod 3)} (hT : T.ncard = 9)
    (hno : ∀ L : Projectivization.Subspace (ZMod 3) (Fin 4 → ZMod 3),
      Module.finrank (ZMod 3) L.submodule = 2 →
        ¬ (L : Set (ℙ (ZMod 3) (Fin 4 → ZMod 3))) ⊆
          Projectivization.affineDirectionSet (ZMod 3) T)
    {a b c : Fin 4 → ZMod 3} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcol : c - a ∈ ZMod 3 ∙ (b - a)) : False := by
  have hdiff_ne : (T \ {a, b, c}).Nonempty := by
    by_contra hempty
    have hsub : T ⊆ ({a, b, c} : Set (Fin 4 → ZMod 3)) :=
      fun x hx ↦ by_contra fun hxnot ↦ hempty ⟨x, hx, hxnot⟩
    have hle : T.ncard ≤ ({a, b, c} : Set (Fin 4 → ZMod 3)).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    have hle3 : ({a, b, c} : Set (Fin 4 → ZMod 3)).ncard ≤ 3 :=
      (Set.ncard_insert_le a _).trans (Nat.succ_le_succ ((Set.ncard_insert_le b _).trans (by simp)))
    omega
  obtain ⟨d, hdT, hd_not⟩ := hdiff_ne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hd_not
  rcases hd_not with ⟨hda, hdb, hdc⟩
  let W : Submodule (ZMod 3) (Fin 4 → ZMod 3) := Submodule.span (ZMod 3) {b - a, d - a}
  have hW : Module.finrank (ZMod 3) W ≤ 2 := finrank_span_pair_le_two (b - a) (d - a)
  have hsub : ({a, b, c, d} : Set (Fin 4 → ZMod 3)) ⊆ T ∩ {x | x - a ∈ W} := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨ha, by simp [W]⟩
    · exact ⟨hb, Submodule.subset_span (Set.mem_insert _ _)⟩
    · exact ⟨hc, Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hcol⟩
    · exact ⟨hdT, Submodule.subset_span (Set.mem_insert_of_mem _ rfl)⟩
  have hcard4 : ({a, b, c, d} : Set (Fin 4 → ZMod 3)).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (by simp [hab, hac, Ne.symm hda]),
      Set.ncard_insert_of_notMem (by simp [hbc, Ne.symm hdb]),
      Set.ncard_insert_of_notMem (by simp [Ne.symm hdc]), Set.ncard_singleton]
  have hle3 := not_four_points_in_affine_plane_of_no_dir_line hno a hW
  have h4le : 4 ≤ (T ∩ {x | x - a ∈ W}).ncard :=
    hcard4.symm.trans_le (Set.ncard_le_ncard hsub (Set.toFinite _))
  omega

private noncomputable def pairDir (s : Finset (Fin 4 → ZMod 3)) :
    ℙ (ZMod 3) (Fin 4 → ZMod 3) :=
  if h : s.card = 2 then
    let hxy := Finset.card_eq_two.mp h
    let x := Classical.choose hxy
    let y := Classical.choose (Classical.choose_spec hxy)
    have hspec : x ≠ y ∧ s = {x, y} := Classical.choose_spec (Classical.choose_spec hxy)
    Projectivization.mk (ZMod 3) (x - y) (sub_ne_zero.mpr hspec.1)
  else
    Projectivization.mk (ZMod 3) (Pi.single 0 1) (by
      intro h0; exact one_ne_zero (α := ZMod 3) (by simpa using congrFun h0 0))

private lemma pairDir_pair {a b : Fin 4 → ZMod 3} (hab : a ≠ b) :
    pairDir {a, b} = Projectivization.mk (ZMod 3) (a - b) (sub_ne_zero.mpr hab) := by
  have hcard : ({a, b} : Finset (Fin 4 → ZMod 3)).card = 2 := Finset.card_pair hab
  simp only [pairDir, hcard, ↓reduceDIte]
  set hxy := Finset.card_eq_two.mp hcard
  set x := Classical.choose hxy
  set y := Classical.choose (Classical.choose_spec hxy)
  have hspec : x ≠ y ∧ ({a, b} : Finset (Fin 4 → ZMod 3)) = {x, y} :=
    Classical.choose_spec (Classical.choose_spec hxy)
  have hx : x = a ∨ x = b := by
    have hxm : x ∈ ({a, b} : Finset (Fin 4 → ZMod 3)) := by rw [hspec.2]; simp
    simpa using hxm
  have hy : y = a ∨ y = b := by
    have hym : y ∈ ({a, b} : Finset (Fin 4 → ZMod 3)) := by rw [hspec.2]; simp
    simpa using hym
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact absurd (hx.trans hy.symm) hspec.1
  · refine (Projectivization.mk_eq_mk_iff' (ZMod 3) _ _ _ _).mpr ⟨1, ?_⟩
    change (1 : ZMod 3) • (a - b) = x - y
    rw [hx, hy, one_smul]
  · refine (Projectivization.mk_eq_mk_iff' (ZMod 3) _ _ _ _).mpr ⟨-1, ?_⟩
    change (-1 : ZMod 3) • (a - b) = x - y
    rw [hx, hy, neg_one_smul, neg_sub]
  · exact absurd (hx.trans hy.symm) hspec.1

private lemma mem_span_sub_of_pairDir_eq {a₁ b₁ a₂ b₂ : Fin 4 → ZMod 3}
    (h1 : a₁ ≠ b₁) (h2 : a₂ ≠ b₂) (hdir : pairDir {a₁, b₁} = pairDir {a₂, b₂}) :
    a₂ - b₂ ∈ ZMod 3 ∙ (b₁ - a₁) := by
  rw [pairDir_pair h1, pairDir_pair h2] at hdir
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' (ZMod 3) _ _ _ _).mp hdir.symm
  rw [Submodule.mem_span_singleton]
  refine ⟨-c, ?_⟩
  calc (-c) • (b₁ - a₁) = c • (a₁ - b₁) := by rw [neg_smul, ← smul_neg, neg_sub]
    _ = a₂ - b₂ := hc

private lemma pairDir_mem_affineDirectionSet {T : Set (Fin 4 → ZMod 3)} [Fintype T]
    {s : Finset (Fin 4 → ZMod 3)} (hs : s ∈ T.toFinset.powersetCard 2) :
    pairDir s ∈ Projectivization.affineDirectionSet (ZMod 3) T := by
  rw [Finset.mem_powersetCard] at hs
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
  rw [pairDir_pair hab]
  exact ⟨a, Set.mem_toFinset.mp (hs.1 (by simp)), b, Set.mem_toFinset.mp (hs.1 (by simp)),
    sub_ne_zero.mpr hab, rfl⟩

private lemma pairDir_injOn_of_no_dir_line {T : Set (Fin 4 → ZMod 3)} [Fintype T]
    (hT : T.ncard = 9)
    (hno : ∀ L : Projectivization.Subspace (ZMod 3) (Fin 4 → ZMod 3),
      Module.finrank (ZMod 3) L.submodule = 2 →
        ¬ (L : Set (ℙ (ZMod 3) (Fin 4 → ZMod 3))) ⊆
          Projectivization.affineDirectionSet (ZMod 3) T) :
    Set.InjOn pairDir (T.toFinset.powersetCard 2 : Set (Finset (Fin 4 → ZMod 3))) := by
  intro s₁ hs₁ s₂ hs₂ hdir
  by_contra hsne
  rw [Finset.mem_coe, Finset.mem_powersetCard] at hs₁ hs₂
  by_cases hinter : (s₁ ∩ s₂).Nonempty
  · obtain ⟨p, hp⟩ := hinter
    obtain ⟨hp1, hp2⟩ := Finset.mem_inter.mp hp
    have extract : ∀ {s : Finset (Fin 4 → ZMod 3)}, s ⊆ T.toFinset → s.card = 2 → p ∈ s →
        ∃ q, q ∈ T ∧ p ≠ q ∧ s = {p, q} := by
      intro s hs hcard hps
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
      simp only [Finset.mem_insert, Finset.mem_singleton] at hps
      rcases hps with rfl | rfl
      · exact ⟨b, Set.mem_toFinset.mp (hs (by simp)), hab, rfl⟩
      · exact ⟨a, Set.mem_toFinset.mp (hs (by simp)), hab.symm, Finset.pair_comm a p⟩
    obtain ⟨q₁, hq1T, hpq1, rfl⟩ := extract hs₁.1 hs₁.2 hp1
    obtain ⟨q₂, hq2T, hpq2, rfl⟩ := extract hs₂.1 hs₂.2 hp2
    have hq12 : q₁ ≠ q₂ := fun h ↦ hsne (by rw [h])
    have hpT : p ∈ T := Set.mem_toFinset.mp (hs₁.1 (by simp))
    have hcol : q₂ - p ∈ ZMod 3 ∙ (q₁ - p) := by
      have hmem := mem_span_sub_of_pairDir_eq hpq1 hpq2 hdir
      rw [← neg_mem_iff] at hmem
      simpa [neg_sub] using hmem
    exact not_collinear_three_of_no_dir_line hT hno hpT hq1T hq2T hpq1 hpq2 hq12 hcol
  · have hdisj : Disjoint s₁ s₂ := Finset.not_nonempty_iff_eq_empty.mp hinter |>
      Finset.disjoint_iff_inter_eq_empty.mpr
    obtain ⟨a₁, b₁, hab1, rfl⟩ := Finset.card_eq_two.mp hs₁.2
    obtain ⟨a₂, b₂, hab2, rfl⟩ := Finset.card_eq_two.mp hs₂.2
    have ha1T : a₁ ∈ T := Set.mem_toFinset.mp (hs₁.1 (by simp))
    have hb1T : b₁ ∈ T := Set.mem_toFinset.mp (hs₁.1 (by simp))
    have ha2T : a₂ ∈ T := Set.mem_toFinset.mp (hs₂.1 (by simp))
    have hb2T : b₂ ∈ T := Set.mem_toFinset.mp (hs₂.1 (by simp))
    rw [Finset.disjoint_left] at hdisj
    have ha1a2 : a₁ ≠ a₂ := fun h ↦ hdisj (a := a₁) (by simp) (by rw [h]; simp)
    have ha1b2 : a₁ ≠ b₂ := fun h ↦ hdisj (a := a₁) (by simp) (by rw [h]; simp)
    have hb1a2 : b₁ ≠ a₂ := fun h ↦ hdisj (a := b₁) (by simp) (by rw [h]; simp)
    have hb1b2 : b₁ ≠ b₂ := fun h ↦ hdisj (a := b₁) (by simp) (by rw [h]; simp)
    let W : Submodule (ZMod 3) (Fin 4 → ZMod 3) := Submodule.span (ZMod 3) {b₁ - a₁, a₂ - a₁}
    have hW : Module.finrank (ZMod 3) W ≤ 2 := finrank_span_pair_le_two (b₁ - a₁) (a₂ - a₁)
    have hmem_span : a₂ - b₂ ∈ W :=
      Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
        (mem_span_sub_of_pairDir_eq hab1 hab2 hdir)
    have hsub : ({a₁, b₁, a₂, b₂} : Set (Fin 4 → ZMod 3)) ⊆ T ∩ {x | x - a₁ ∈ W} := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | hx
      · exact ⟨ha1T, by simp [W]⟩
      · exact ⟨hb1T, Submodule.subset_span (Set.mem_insert _ _)⟩
      · exact ⟨ha2T, Submodule.subset_span (Set.mem_insert_of_mem _ rfl)⟩
      · rw [hx]
        refine ⟨hb2T, ?_⟩
        change b₂ - a₁ ∈ W
        have heq : b₂ - a₁ = (a₂ - a₁) - (a₂ - b₂) := by abel
        rw [heq]
        exact W.sub_mem (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)) hmem_span
    have hcard4 : ({a₁, b₁, a₂, b₂} : Set (Fin 4 → ZMod 3)).ncard = 4 := by
      rw [Set.ncard_insert_of_notMem (by simp [hab1, ha1a2, ha1b2]),
        Set.ncard_insert_of_notMem (by simp [hb1a2, hb1b2]),
        Set.ncard_insert_of_notMem (by simp [hab2]), Set.ncard_singleton]
    have hle3 := not_four_points_in_affine_plane_of_no_dir_line hno a₁ hW
    have h4le : 4 ≤ (T ∩ {x | x - a₁ ∈ W}).ncard :=
      hcard4.symm.trans_le (Set.ncard_le_ncard hsub (Set.toFinite _))
    omega

/-- **Ternary direction lemma (`lem:dir9`)**: every $9$-point subset of `Fin 4 → ZMod 3`
determines all projective points of some projective line in `PG(3, 3)`. -/
theorem hasDirectionLineProperty_zmod_three_fin_four :
    Projectivization.HasDirectionLineProperty (ZMod 3) (Fin 4 → ZMod 3) := by
  classical
  rw [Projectivization.hasDirectionLineProperty_iff]
  refine ⟨inferInstance, fun T hT ↦ ?_⟩
  rw [Nat.card_zmod] at hT
  by_contra hno
  push Not at hno
  let _ : Fintype T := Fintype.ofFinite T
  let P : Finset (Finset (Fin 4 → ZMod 3)) := T.toFinset.powersetCard 2
  have hPcard : P.card = 36 := by
    rw [Finset.card_powersetCard, ← Set.ncard_eq_toFinset_card', hT]
    decide
  have hinj : Set.InjOn pairDir (P : Set (Finset (Fin 4 → ZMod 3))) :=
    pairDir_injOn_of_no_dir_line hT hno
  have hImg_sub : (P.image pairDir : Set (ℙ (ZMod 3) (Fin 4 → ZMod 3))) ⊆
      Projectivization.affineDirectionSet (ZMod 3) T := by
    rintro q hq
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hq
    obtain ⟨s, hs, rfl⟩ := hq
    exact pairDir_mem_affineDirectionSet hs
  have h36 : 36 ≤ (Projectivization.affineDirectionSet (ZMod 3) T).ncard := by
    rw [← hPcard, ← Finset.card_image_of_injOn hinj, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hImg_sub (Set.toFinite _)
  let B : Set (ℙ (ZMod 3) (Fin 4 → ZMod 3)) :=
    Set.univ \ Projectivization.affineDirectionSet (ZMod 3) T
  have huniv : (Set.univ : Set (ℙ (ZMod 3) (Fin 4 → ZMod 3))).ncard = 40 := by
    rw [Projectivization.ncard_univ_eq_qSum, Nat.card_zmod, Module.finrank_fin_fun]
    decide
  have hB_le : B.ncard ≤ 4 := by
    rw [Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _), huniv]
    omega
  have hB_blk : Projectivization.IsBlockingSet 2 B := fun L hL ↦ by
    obtain ⟨p, hpL, hpD⟩ := Set.not_subset.mp (hno L hL)
    exact ⟨p, hpL, Set.mem_univ p, hpD⟩
  have hbb := Projectivization.bose_burton_card_le (K := ZMod 3) (V := Fin 4 → ZMod 3) (k := 2)
    (by omega) (by rw [Module.finrank_fin_fun]; omega) hB_blk
  rw [Nat.card_zmod, Module.finrank_fin_fun] at hbb
  have hq13 : Projectivization.qSum 3 (4 - 2 + 1) = 13 := by decide
  omega

/-- Explicit corollary of `lem:dir9`: any $9$-element subset `T ⊆ Fin 4 → ZMod 3` contains all
points of some projective line `L` (`finrank = 2`) in its affine direction set. -/
theorem exists_line_subset_affineDirectionSet_fin_four_zmod_three
    {T : Set (Fin 4 → ZMod 3)} (hT : T.ncard = 9) :
    ∃ L : Projectivization.Subspace (ZMod 3) (Fin 4 → ZMod 3),
      Module.finrank (ZMod 3) L.submodule = 2 ∧
        (L : Set (ℙ (ZMod 3) (Fin 4 → ZMod 3))) ⊆
          Projectivization.affineDirectionSet (ZMod 3) T :=
  (Projectivization.hasDirectionLineProperty_iff.mp
    hasDirectionLineProperty_zmod_three_fin_four).2 T (by simpa [Nat.card_zmod] using hT)

end TernaryDirectionLemma

/-! ### 2. Ternary and Binary Extension & Maximality (`thm:93`, `cor:93max`, `prop:42max`) -/

section SmallParameterResults

private theorem hasDirectionLineProperty_of_zmod_fin_four {p : ℕ} [Fact p.Prime]
    (hprop : Projectivization.HasDirectionLineProperty (ZMod p) (Fin 4 → ZMod p))
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hcard : Nat.card F = p) (hdim : Module.finrank F V = 4) :
    Projectivization.HasDirectionLineProperty F V := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hp : Fintype.card F = p := by simpa [Nat.card_eq_fintype_card] using hcard
  let φ : ZMod p ≃+* F := ZMod.ringEquivOfPrime F Fact.out hp
  have _ : RingHomInvPair φ.toRingHom φ.symm.toRingHom :=
    ⟨RingHom.ext φ.symm_apply_apply, RingHom.ext φ.apply_symm_apply⟩
  have _ : RingHomInvPair φ.symm.toRingHom φ.toRingHom :=
    ⟨RingHom.ext φ.apply_symm_apply, RingHom.ext φ.symm_apply_apply⟩
  let eF : (Fin 4 → ZMod p) ≃ₛₗ[φ.toRingHom] (Fin 4 → F) :=
    { toFun := fun x i ↦ φ (x i)
      map_add' := fun x y ↦ by ext i; simp [map_add]
      map_smul' := fun c x ↦ by ext i; simp [map_mul]
      invFun := fun y i ↦ φ.symm (y i)
      left_inv := fun x ↦ by ext i; simp
      right_inv := fun y ↦ by ext i; simp }
  exact (hprop.semilinearEquiv eF).semilinearEquiv
    ((Module.finBasis F V).reindex (finCongr hdim)).equivFun.symm

/-- Transfer of `lem:dir9` to any $4$-dimensional space over a finite field of order $3$. -/
theorem hasDirectionLineProperty_of_card_eq_three {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hcard : Nat.card F = 3) (hdim : Module.finrank F V = 4) :
    Projectivization.HasDirectionLineProperty F V := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact hasDirectionLineProperty_of_zmod_fin_four
    hasDirectionLineProperty_zmod_three_fin_four hcard hdim

/-- Transfer of `Projectivization.hasDirectionLineProperty_zmod_two_fin_four` to any
$4$-dimensional space over a finite field of order $2$. -/
theorem hasDirectionLineProperty_of_card_eq_two {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hcard : Nat.card F = 2) (hdim : Module.finrank F V = 4) :
    Projectivization.HasDirectionLineProperty F V := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact hasDirectionLineProperty_of_zmod_fin_four
    Projectivization.hasDirectionLineProperty_zmod_two_fin_four hcard hdim

/-- Binary direction-line corollary: any $4$-element subset `T ⊆ Fin 4 → ZMod 2` contains all
points of some projective line `L` (`finrank = 2`) in its affine direction set. -/
theorem exists_line_subset_affineDirectionSet_fin_four_zmod_two
    {T : Set (Fin 4 → ZMod 2)} (hT : T.ncard = 4) :
    ∃ L : Projectivization.Subspace (ZMod 2) (Fin 4 → ZMod 2),
      Module.finrank (ZMod 2) L.submodule = 2 ∧
        (L : Set (ℙ (ZMod 2) (Fin 4 → ZMod 2))) ⊆
          Projectivization.affineDirectionSet (ZMod 2) T :=
  (Projectivization.hasDirectionLineProperty_iff.mp
    Projectivization.hasDirectionLineProperty_zmod_two_fin_four).2 T
      (by simpa [Nat.card_zmod] using hT)

private theorem isExtendable_iff_isAdditivelyExtendable_of_hasDirectionLineProperty
    {F E : Type*} [Field F] [Field E] [Fintype E] [Algebra F E] [DecidableEq E]
    (hm : Module.finrank F E = 2) {n d : ℕ} {C : Submodule F (Fin n → E)}
    (hC : IsAdditiveCode F E n 2 d C)
    (hdir : Projectivization.HasDirectionLineProperty F (Fin (2 * Module.finrank F E) → F)) :
    IsExtendable (Fintype.card E) n 2 d (C : Set (Fin n → E)) ↔
      IsAdditivelyExtendable F E n 2 d C := by
  refine ⟨fun hex ↦ ?_, fun hadd ↦ hadd.isExtendable⟩
  let ε := hC.encodingEquiv
  obtain ⟨T, hTcard, hTtrans⟩ := hex.exists_transversal_ncard_eq hC ε
  have hTcard2 : T.ncard = Nat.card F ^ 2 := by
    rwa [show 2 * Module.finrank F E - Module.finrank F E = 2 by omega] at hTcard
  obtain ⟨L, hLdim, hLsub⟩ := (Projectivization.hasDirectionLineProperty_iff.mp hdir).2 T hTcard2
  have hLdisj : Disjoint (L : Set (ℙ F (Fin (2 * Module.finrank F E) → F)))
      (fatPoints (dualSystem ε) d) :=
    (isTransversal_iff.mp hTtrans).mono_left hLsub
  have hLdim' : Module.finrank F L.submodule = 2 * Module.finrank F E - Module.finrank F E := by
    omega
  exact (isAdditivelyExtendable_iff_exists_disjoint_flat hC ε).mpr ⟨L, hLdim', hLdisj⟩

private theorem isMaximal_tfae_of_extendable_iff
    {F E : Type*} [Field F] [Field E] [Fintype E] [Algebra F E] [DecidableEq E]
    (hm : Module.finrank F E = 2) {n d : ℕ} {C : Submodule F (Fin n → E)}
    (hC : IsAdditiveCode F E n 2 d C)
    (hext : IsExtendable (Fintype.card E) n 2 d (C : Set (Fin n → E)) ↔
      IsAdditivelyExtendable F E n 2 d C)
    (b : Module.Basis (Fin 2) F E)
    (ε : (Fin (2 * Module.finrank F E) → F) ≃ₗ[F] C) :
    [ IsMaximal (Fintype.card E) n 2 d (C : Set (Fin n → E)),
      IsAdditivelyMaximal F E n 2 d C,
      ∀ L : Projectivization.Subspace F (Fin (2 * Module.finrank F E) → F),
        Module.finrank F L.submodule = 2 →
          ((L : Set (ℙ F (Fin (2 * Module.finrank F E) → F))) ∩
            fatPoints (dualSystem ε) d).Nonempty,
      ¬ ∃ (σ : Projectivization.Subspace F (Fin (2 * Module.finrank F E) → F))
          (C' : Submodule F (Fin (n + 1) → E))
          (ε' : (Fin (2 * Module.finrank F E) → F) ≃ₗ[F] C'),
          Module.finrank F σ.submodule = Module.finrank F E ∧
            IsAdditiveCode F E (n + 1) 2 (d + 1) C' ∧
            Fin.snoc (projSystem b ε) σ = projSystem b ε' ].TFAE := by
  have h12 : IsMaximal (Fintype.card E) n 2 d (C : Set (Fin n → E)) ↔
      IsAdditivelyMaximal F E n 2 d C := by
    rw [isMaximal_iff, isAdditivelyMaximal_iff, hext]
    exact and_congr_left fun _ ↦ ⟨fun _ ↦ hC, fun _ ↦ hC.isGeneralCode⟩
  have htfae := isAdditivelyMaximal_tfae hC ε b
  have h2m : 2 * Module.finrank F E - Module.finrank F E = 2 := by omega
  have h23 := htfae.out 1 2
  have h34 := htfae.out 2 3
  rw [h2m] at h23 h34
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_have 3 ↔ 4 := h34
  tfae_finish

/-- **Ternary extension theorem (`thm:93`)**: an additive $(n, 2, d)_{9/3}$-code is extendable if
and only if it admits an additive extension (generalizing `thm:93` beyond nondegenerate codes). -/
theorem isExtendable_iff_isAdditivelyExtendable_nine_three
    {F E : Type*} [Field F] [Field E] [Fintype E] [Algebra F E] [DecidableEq E]
    (hF : Nat.card F = 3) (hm : Module.finrank F E = 2) {n d : ℕ}
    {C : Submodule F (Fin n → E)} (hC : IsAdditiveCode F E n 2 d C) :
    IsExtendable (Fintype.card E) n 2 d (C : Set (Fin n → E)) ↔
      IsAdditivelyExtendable F E n 2 d C := by
  have _ : Finite F := hC.finite_left
  have hdim : Module.finrank F (Fin (2 * Module.finrank F E) → F) = 4 := by
    rw [Module.finrank_fin_fun, hm]
  exact isExtendable_iff_isAdditivelyExtendable_of_hasDirectionLineProperty hm hC
    (hasDirectionLineProperty_of_card_eq_three hF hdim)

/-- **Ternary maximality characterization (`cor:93max`)**: an additive $(n, 2, d)_{9/3}$-code is
maximal iff it is additively maximal iff every line of $\mathrm{PG}(3, 3)$ meets
`fatPoints (dualSystem ε) d` iff its projective system of lines is complete. -/
theorem isMaximal_tfae_nine_three
    {F E : Type*} [Field F] [Field E] [Fintype E] [Algebra F E] [DecidableEq E]
    (hF : Nat.card F = 3) (hm : Module.finrank F E = 2) {n d : ℕ}
    {C : Submodule F (Fin n → E)} (hC : IsAdditiveCode F E n 2 d C)
    (b : Module.Basis (Fin 2) F E)
    (ε : (Fin (2 * Module.finrank F E) → F) ≃ₗ[F] C) :
    [ IsMaximal (Fintype.card E) n 2 d (C : Set (Fin n → E)),
      IsAdditivelyMaximal F E n 2 d C,
      ∀ L : Projectivization.Subspace F (Fin (2 * Module.finrank F E) → F),
        Module.finrank F L.submodule = 2 →
          ((L : Set (ℙ F (Fin (2 * Module.finrank F E) → F))) ∩
            fatPoints (dualSystem ε) d).Nonempty,
      ¬ ∃ (σ : Projectivization.Subspace F (Fin (2 * Module.finrank F E) → F))
          (C' : Submodule F (Fin (n + 1) → E))
          (ε' : (Fin (2 * Module.finrank F E) → F) ≃ₗ[F] C'),
          Module.finrank F σ.submodule = Module.finrank F E ∧
            IsAdditiveCode F E (n + 1) 2 (d + 1) C' ∧
            Fin.snoc (projSystem b ε) σ = projSystem b ε' ].TFAE :=
  isMaximal_tfae_of_extendable_iff hm hC
    (isExtendable_iff_isAdditivelyExtendable_nine_three hF hm hC) b ε

/-- **Quaternary binary extension theorem**: an additive $(n, 2, d)_{4/2}$-code is extendable if
and only if it admits an additive extension. -/
theorem isExtendable_iff_isAdditivelyExtendable_four_two
    {F E : Type*} [Field F] [Field E] [Fintype E] [Algebra F E] [DecidableEq E]
    (hF : Nat.card F = 2) (hm : Module.finrank F E = 2) {n d : ℕ}
    {C : Submodule F (Fin n → E)} (hC : IsAdditiveCode F E n 2 d C) :
    IsExtendable (Fintype.card E) n 2 d (C : Set (Fin n → E)) ↔
      IsAdditivelyExtendable F E n 2 d C := by
  have _ : Finite F := hC.finite_left
  have hdim : Module.finrank F (Fin (2 * Module.finrank F E) → F) = 4 := by
    rw [Module.finrank_fin_fun, hm]
  exact isExtendable_iff_isAdditivelyExtendable_of_hasDirectionLineProperty hm hC
    (hasDirectionLineProperty_of_card_eq_two hF hdim)

/-- **Quaternary binary maximality characterization (`prop:42max`)**: an additive
$(n, 2, d)_{4/2}$-code is maximal iff it is additively maximal iff every line of $\mathrm{PG}(3, 2)$
meets `fatPoints (dualSystem ε) d` iff its projective system of lines is complete. -/
theorem isMaximal_tfae_four_two
    {F E : Type*} [Field F] [Field E] [Fintype E] [Algebra F E] [DecidableEq E]
    (hF : Nat.card F = 2) (hm : Module.finrank F E = 2) {n d : ℕ}
    {C : Submodule F (Fin n → E)} (hC : IsAdditiveCode F E n 2 d C)
    (b : Module.Basis (Fin 2) F E)
    (ε : (Fin (2 * Module.finrank F E) → F) ≃ₗ[F] C) :
    [ IsMaximal (Fintype.card E) n 2 d (C : Set (Fin n → E)),
      IsAdditivelyMaximal F E n 2 d C,
      ∀ L : Projectivization.Subspace F (Fin (2 * Module.finrank F E) → F),
        Module.finrank F L.submodule = 2 →
          ((L : Set (ℙ F (Fin (2 * Module.finrank F E) → F))) ∩
            fatPoints (dualSystem ε) d).Nonempty,
      ¬ ∃ (σ : Projectivization.Subspace F (Fin (2 * Module.finrank F E) → F))
          (C' : Submodule F (Fin (n + 1) → E))
          (ε' : (Fin (2 * Module.finrank F E) → F) ≃ₗ[F] C'),
          Module.finrank F σ.submodule = Module.finrank F E ∧
            IsAdditiveCode F E (n + 1) 2 (d + 1) C' ∧
            Fin.snoc (projSystem b ε) σ = projSystem b ε' ].TFAE :=
  isMaximal_tfae_of_extendable_iff hm hC
    (isExtendable_iff_isAdditivelyExtendable_four_two hF hm hC) b ε

end SmallParameterResults

end Papers.arxiv_2607_22297

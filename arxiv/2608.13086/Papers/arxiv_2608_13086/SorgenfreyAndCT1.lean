module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongqiang Yang, Nada Wu, "Axioms of
   Continuous Separation", arXiv:2608.13086, https://arxiv.org/abs/2608.13086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13086.Defs
public import PaperLib.Topology.Order.SorgenfreyLine
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Constructions

import Papers.arxiv_2608_13086.Basic
import Papers.arxiv_2608_13086.CT2NotCT3
import Mathlib.Order.Filter.Cofinite
import Mathlib.Topology.Separation.Basic

/-!
# The Sorgenfrey Line and $CT_1$-Not-$CT_2$ Counterexamples (§5b, §6)

This module formalizes the Sorgenfrey line example from Section 5b and all of Section 6 of Yang
and Wu ("Axioms of Continuous Separation", `arXiv:2608.13086`), under standard Lean axioms:

- **Sorgenfrey line $\mathbb{R}_l$ (§5b, L1130–1155)**: `sorgenfreyLine_ct2_not_ct3` establishes
  that `TopologicalSpace.SorgenfreyLine` is $CT_2$ but not $CT_3$ (stated on `PaperLib`'s
  canonical lower-limit convention $[a, b)$, homeomorphic to the upper-limit convention $(a, b]$
  via negation).
- **Cofinite topology (§6, Example `T_1-not-T_2`, L1159–1163)**: `cofinite_ct1_not_ct2` proves
  that every infinite set with the cofinite topology is $CT_1$ but not $CT_2$.
- **One-point compactification of uncountable discrete spaces (§6, Example `one-point`,
  L1166–1184)**: `onePoint_uncountable_discrete_ct1_t2_not_ct2` proves that `OnePoint D` for an
  uncountable discrete space $D$ is $CT_1$, $T_2$, and compact, yet not $CT_2$.

## Main declarations

- `Papers.arxiv_2608_13086.sorgenfreyLine_ct2_not_ct3`.
- `Papers.arxiv_2608_13086.cofinite_ct1_not_ct2`.
- `Papers.arxiv_2608_13086.onePoint_uncountable_discrete_ct1_t2_not_ct2`.

## Source correspondence

- `Axioms-of-contiuous-separation_2.tex` (`arXiv:2608.13086`):
  - Example (L1130–1155): `sorgenfreyLine_ct2_not_ct3`.
  - Example `T_1-not-T_2` (L1159–1163): `cofinite_ct1_not_ct2`.
  - Example `one-point` (L1166–1184): `onePoint_uncountable_discrete_ct1_t2_not_ct2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_13086

open Filter Function Set TopologicalSpace Topology

/-! ### The Sorgenfrey Line $\mathbb{R}_l$ (§5b, L1130–1155) -/

section SorgenfreyExample

open NonemptyCloseds.VietorisSubspace (upperOpen lowerOpen isOpen_upperOpen isOpen_lowerOpen
  mem_upperOpen_iff mem_lowerOpen_iff isTopologicalBasis_splitOpen splitOpen_def)

private lemma continuous_vietoris_of_upper_lower_sorg {Z X : Type*} [TopologicalSpace Z]
    [TopologicalSpace X] {f : Z → VietorisCloseds X}
    (hup : ∀ U : Set X, IsOpen U → IsOpen (f ⁻¹' upperOpen U))
    (hlo : ∀ V : Set X, IsOpen V → IsOpen (f ⁻¹' lowerOpen V)) : Continuous f := by
  rw [isTopologicalBasis_splitOpen.continuous_iff]
  rintro _ ⟨k, U₀, U, hU₀, hU, rfl⟩
  rw [splitOpen_def, Set.preimage_inter, Set.preimage_iInter]
  exact (hup U₀ hU₀).inter (isOpen_iInter_of_finite fun i ↦ hlo (U i) (hU i))

private noncomputable def sorgL (x : SorgenfreyLine) : VietorisCloseds SorgenfreyLine :=
  VietorisCloseds.ofNonemptyCloseds
    ⟨⟨Set.Iic x, (isClosed_Iic (a := x.toReal)).preimage SorgenfreyLine.continuous_toReal⟩,
      ⟨x, Set.mem_Iic.mpr le_rfl⟩⟩

private noncomputable def sorgR (x : SorgenfreyLine) : VietorisCloseds SorgenfreyLine :=
  VietorisCloseds.ofNonemptyCloseds
    ⟨⟨Set.Ici x, SorgenfreyLine.isClosed_Ici x⟩, ⟨x, Set.mem_Ici.mpr le_rfl⟩⟩

private lemma coe_sorgL (x : SorgenfreyLine) : (sorgL x : Set SorgenfreyLine) = Set.Iic x := rfl

private lemma coe_sorgR (x : SorgenfreyLine) : (sorgR x : Set SorgenfreyLine) = Set.Ici x := rfl

private lemma continuous_sorgL : Continuous sorgL := by
  refine continuous_vietoris_of_upper_lower_sorg (fun U hU ↦ ?_) (fun V _ ↦ ?_)
  · rw [isOpen_iff_forall_mem_open]; intro x₀ hx₀
    simp only [Set.mem_preimage, mem_upperOpen_iff, coe_sorgL] at hx₀
    obtain ⟨b, hx₀b, hb_sub⟩ := SorgenfreyLine.isOpen_iff_forall_exists_Ico.mp hU x₀
      (hx₀ (Set.mem_Iic.mpr le_rfl))
    refine ⟨Set.Ico x₀ b, fun x hx y hy ↦ ?_, SorgenfreyLine.isOpen_Ico x₀ b,
      Set.left_mem_Ico.mpr hx₀b⟩
    rw [coe_sorgL, Set.mem_Iic] at hy
    by_cases hy₀ : y ≤ x₀
    · exact hx₀ (Set.mem_Iic.mpr hy₀)
    · exact hb_sub ⟨(not_le.mp hy₀).le, lt_of_le_of_lt hy hx.2⟩
  · rw [isOpen_iff_forall_mem_open]; intro x₀ hx₀
    simp only [Set.mem_preimage, mem_lowerOpen_iff, coe_sorgL] at hx₀
    obtain ⟨y, hyx₀, hyV⟩ := hx₀
    refine ⟨Set.Ici x₀, fun x hx ↦ ⟨y, ?_, hyV⟩, SorgenfreyLine.isOpen_Ici x₀,
      Set.mem_Ici.mpr le_rfl⟩
    rw [coe_sorgL, Set.mem_Iic]
    exact le_trans hyx₀ (Set.mem_Ici.mp hx)

private lemma continuous_sorgR : Continuous sorgR := by
  refine continuous_vietoris_of_upper_lower_sorg (fun _ _ ↦ ?_) (fun V hV ↦ ?_)
  · rw [isOpen_iff_forall_mem_open]; intro x₀ hx₀
    simp only [Set.mem_preimage, mem_upperOpen_iff, coe_sorgR] at hx₀
    refine ⟨Set.Ici x₀, fun x hx y hy ↦ hx₀ ?_, SorgenfreyLine.isOpen_Ici x₀,
      Set.mem_Ici.mpr le_rfl⟩
    rw [coe_sorgR, Set.mem_Ici] at hy
    exact Set.mem_Ici.mpr (le_trans (Set.mem_Ici.mp hx) hy)
  · rw [isOpen_iff_forall_mem_open]; intro x₀ hx₀
    simp only [Set.mem_preimage, mem_lowerOpen_iff, coe_sorgR] at hx₀
    obtain ⟨y, hx₀y, hyV⟩ := hx₀
    by_cases hy_eq : y = x₀
    · subst hy_eq
      obtain ⟨b, hx₀b, hb_sub⟩ := SorgenfreyLine.isOpen_iff_forall_exists_Ico.mp hV y hyV
      let m : SorgenfreyLine := SorgenfreyLine.ofReal ((y.toReal + b.toReal) / 2)
      have hyb : y.toReal < b.toReal := SorgenfreyLine.toReal_lt_toReal.mpr hx₀b
      have hym : y < m := SorgenfreyLine.toReal_lt_toReal.mp (by
        rw [SorgenfreyLine.toReal_ofReal]; linarith)
      have hmb : m < b := SorgenfreyLine.toReal_lt_toReal.mp (by
        rw [SorgenfreyLine.toReal_ofReal]; linarith)
      exact ⟨Set.Ico y m, fun x hx ↦ ⟨m, hx.2.le, hb_sub ⟨hym.le, hmb⟩⟩,
        SorgenfreyLine.isOpen_Ico y m, Set.left_mem_Ico.mpr hym⟩
    · exact ⟨Set.Ico x₀ y, fun x hx ↦ ⟨y, hx.2.le, hyV⟩,
        SorgenfreyLine.isOpen_Ico x₀ y, Set.left_mem_Ico.mpr (lt_of_le_of_ne hx₀y (Ne.symm hy_eq))⟩

private noncomputable def sorgMid (p : SorgenfreyLine × SorgenfreyLine) : SorgenfreyLine :=
  SorgenfreyLine.ofReal ((p.1.toReal + p.2.toReal) / 2)

private lemma continuous_sorgMid : Continuous sorgMid := by
  rw [continuous_iff_continuousAt]; rintro ⟨x, y⟩
  rw [ContinuousAt, nhds_prod_eq,
    ((SorgenfreyLine.hasBasis_nhds_Ico x).prod (SorgenfreyLine.hasBasis_nhds_Ico y)).tendsto_iff
      (SorgenfreyLine.hasBasis_nhds_Ico (sorgMid (x, y)))]
  intro c hc
  let ε : ℝ := c.toReal - (x.toReal + y.toReal) / 2
  have hlt : (x.toReal + y.toReal) / 2 < c.toReal := by
    simpa [sorgMid] using SorgenfreyLine.toReal_lt_toReal.mpr hc
  have hε : 0 < ε := sub_pos.mpr hlt
  refine ⟨(x + SorgenfreyLine.ofReal ε, y + SorgenfreyLine.ofReal ε), ⟨?_, ?_⟩, ?_⟩
  · rw [← SorgenfreyLine.toReal_lt_toReal, SorgenfreyLine.toReal_add, SorgenfreyLine.toReal_ofReal]
    linarith
  · rw [← SorgenfreyLine.toReal_lt_toReal, SorgenfreyLine.toReal_add, SorgenfreyLine.toReal_ofReal]
    linarith
  · rintro ⟨u, v⟩ ⟨⟨hux, huvx⟩, ⟨hvy, hvvy⟩⟩
    have h1 : x.toReal ≤ u.toReal := SorgenfreyLine.toReal_le_toReal.mpr hux
    have h2 : y.toReal ≤ v.toReal := SorgenfreyLine.toReal_le_toReal.mpr hvy
    have hu' : u.toReal < x.toReal + ε := by
      simpa using SorgenfreyLine.toReal_lt_toReal.mpr huvx
    have hv' : v.toReal < y.toReal + ε := by
      simpa using SorgenfreyLine.toReal_lt_toReal.mpr hvvy
    refine ⟨SorgenfreyLine.toReal_le_toReal.mp ?_, SorgenfreyLine.toReal_lt_toReal.mp ?_⟩
    · simp only [sorgMid, SorgenfreyLine.toReal_ofReal]; linarith
    · simp only [sorgMid, SorgenfreyLine.toReal_ofReal]; dsimp only [ε] at hu' hv'; linarith

/-- Example (L1130–1155): the Sorgenfrey line $\mathbb{R}_l$ is $CT_2$ but not $CT_3$. -/
theorem sorgenfreyLine_ct2_not_ct3 :
    CT2Space TopologicalSpace.SorgenfreyLine ∧ ¬ CT3Space TopologicalSpace.SorgenfreyLine := by
  refine ⟨?_, ?_⟩
  · classical
    rw [ct2Space_iff_offDiag]
    simp only [isCT2MapOffDiag_iff]
    let φ : offDiag SorgenfreyLine →
        VietorisCloseds SorgenfreyLine × VietorisCloseds SorgenfreyLine := fun p ↦
      if p.1.1 < p.1.2 then (sorgR (sorgMid p.1), sorgL (sorgMid p.1))
      else (sorgL (sorgMid p.1), sorgR (sorgMid p.1))
    let φ₁ : offDiag SorgenfreyLine →
        VietorisCloseds SorgenfreyLine × VietorisCloseds SorgenfreyLine :=
      fun p ↦ (sorgR (sorgMid p.1), sorgL (sorgMid p.1))
    let φ₂ : offDiag SorgenfreyLine →
        VietorisCloseds SorgenfreyLine × VietorisCloseds SorgenfreyLine :=
      fun p ↦ (sorgL (sorgMid p.1), sorgR (sorgMid p.1))
    have hφ₁_cont : Continuous φ₁ :=
      (continuous_sorgR.comp (continuous_sorgMid.comp continuous_subtype_val)).prodMk
        (continuous_sorgL.comp (continuous_sorgMid.comp continuous_subtype_val))
    have hφ₂_cont : Continuous φ₂ :=
      (continuous_sorgL.comp (continuous_sorgMid.comp continuous_subtype_val)).prodMk
        (continuous_sorgR.comp (continuous_sorgMid.comp continuous_subtype_val))
    have hU₁_open : IsOpen {p : offDiag SorgenfreyLine | p.1.1 < p.1.2} :=
      (isOpen_lt (SorgenfreyLine.continuous_toReal.comp continuous_fst)
        (SorgenfreyLine.continuous_toReal.comp continuous_snd)).preimage continuous_subtype_val
    have hU₂_open : IsOpen {p : offDiag SorgenfreyLine | p.1.2 < p.1.1} :=
      (isOpen_lt (SorgenfreyLine.continuous_toReal.comp continuous_snd)
        (SorgenfreyLine.continuous_toReal.comp continuous_fst)).preimage continuous_subtype_val
    refine ⟨φ, continuous_iff_continuousAt.mpr fun p ↦ ?_, fun p ↦ ?_⟩
    · rcases lt_trichotomy p.1.1 p.1.2 with hlt | heq | hgt
      · refine hφ₁_cont.continuousAt.congr_of_eventuallyEq ?_
        filter_upwards [hU₁_open.mem_nhds hlt] with q hq; simp [φ, φ₁, hq]
      · exact absurd heq (mem_offDiag_iff.mp p.2)
      · refine hφ₂_cont.continuousAt.congr_of_eventuallyEq ?_
        filter_upwards [hU₂_open.mem_nhds hgt] with q hq; simp [φ, φ₂, not_lt.mpr hq.le]
    · rcases lt_trichotomy p.1.1 p.1.2 with hlt | heq | hgt
      · have h12 : p.1.1.toReal < p.1.2.toReal := SorgenfreyLine.toReal_lt_toReal.mpr hlt
        have hxm : p.1.1 < sorgMid p.1 := SorgenfreyLine.toReal_lt_toReal.mp (by
          simp only [sorgMid, SorgenfreyLine.toReal_ofReal]; linarith)
        have hmy : sorgMid p.1 < p.1.2 := SorgenfreyLine.toReal_lt_toReal.mp (by
          simp only [sorgMid, SorgenfreyLine.toReal_ofReal]; linarith)
        simp only [φ, hlt, ↓reduceIte, coe_sorgR, coe_sorgL]
        refine ⟨?_, not_le.mpr hxm, not_le.mpr hmy⟩
        ext z; simp only [Set.mem_union, Set.mem_Ici, Set.mem_Iic, Set.mem_univ, iff_true]
        exact le_total (sorgMid p.1) z
      · exact absurd heq (mem_offDiag_iff.mp p.2)
      · have h21 : p.1.2.toReal < p.1.1.toReal := SorgenfreyLine.toReal_lt_toReal.mpr hgt
        have hym : p.1.2 < sorgMid p.1 := SorgenfreyLine.toReal_lt_toReal.mp (by
          simp only [sorgMid, SorgenfreyLine.toReal_ofReal]; linarith)
        have hmx : sorgMid p.1 < p.1.1 := SorgenfreyLine.toReal_lt_toReal.mp (by
          simp only [sorgMid, SorgenfreyLine.toReal_ofReal]; linarith)
        simp only [φ, not_lt.mpr hgt.le, ↓reduceIte, coe_sorgL, coe_sorgR]
        refine ⟨?_, not_le.mpr hmx, not_le.mpr hym⟩
        ext z; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_univ, iff_true]
        exact le_total z (sorgMid p.1)
  · intro _
    have _ : SeparableSpace (Set.univ : Set SorgenfreyLine) :=
      (Homeomorph.Set.univ SorgenfreyLine).symm.surjective.denseRange.separableSpace
        (Homeomorph.Set.univ SorgenfreyLine).symm.continuous
    have _ : MetrizableSpace (Set.univ : Set SorgenfreyLine) :=
      metrizableSpace_subspace_of_ct3_separable _
    exact SorgenfreyLine.not_metrizableSpace
      (Homeomorph.Set.univ SorgenfreyLine).symm.isEmbedding.metrizableSpace

end SorgenfreyExample

/-! ### Section 6: $CT_1$-Spaces Which Are Not $CT_2$ (`T_1-not-T_2`, `one-point`) -/

section CT1NotCT2

/-- Example `T_1-not-T_2` (L1159–1163): any infinite set with the cofinite topology is $CT_1$
but not $CT_2$. -/
theorem cofinite_ct1_not_ct2 (X : Type*) [Infinite X] :
    CT1Space (CofiniteTopology X) ∧ ¬ CT2Space (CofiniteTopology X) := by
  refine ⟨ct1Space_of_t1Space, fun _ ↦ ?_⟩
  have ht2 : T2Space (CofiniteTopology X) := ct2Space_to_t2Space _
  have : Infinite (CofiniteTopology X) := CofiniteTopology.of.infinite_iff.mp inferInstance
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (CofiniteTopology X)
  obtain ⟨U, V, hUo, hVo, hxU, hyV, hdisj⟩ := @t2_separation _ _ ht2 x y hxy
  have hfin : (U ∩ V)ᶜ.Finite := by
    rw [Set.compl_inter]
    exact ((CofiniteTopology.isOpen_iff.mp hUo) ⟨x, hxU⟩).union
      ((CofiniteTopology.isOpen_iff.mp hVo) ⟨y, hyV⟩)
  have hinf : (U ∩ V).Infinite := _root_.compl_compl (U ∩ V) ▸ hfin.infinite_compl
  obtain ⟨z, hzU, hzV⟩ := hinf.nonempty
  exact Set.disjoint_left.mp hdisj hzU hzV

/-- Example `one-point` (L1166–1184): the one-point compactification of any uncountable discrete
space is $CT_1$, $T_2$, and compact, yet not $CT_2$. -/
theorem onePoint_uncountable_discrete_ct1_t2_not_ct2 (D : Type*) [TopologicalSpace D]
    [DiscreteTopology D] (hD : ¬ Countable D) :
    CT1Space (OnePoint D) ∧ T2Space (OnePoint D) ∧ CompactSpace (OnePoint D) ∧
      ¬ CT2Space (OnePoint D) := by
  classical
  have _ : WeaklyLocallyCompactSpace D := ⟨fun x ↦ ⟨{x}, isCompact_singleton, by simp⟩⟩
  refine ⟨ct1Space_of_t1Space, inferInstance, inferInstance, fun hct2 ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := (ct2Space_iff_offDiag (OnePoint D)).mp hct2
  obtain ⟨hφ_cont, hφ_spec⟩ := isCT2MapOffDiag_iff.mp hφ
  have hiso_coe : ∀ d : D, IsOpen ({(d : OnePoint D)} : Set (OnePoint D)) := fun d ↦ by
    rw [← Set.image_singleton, OnePoint.isOpen_image_coe]; exact isOpen_discrete {d}
  have hfin_of_notMem : ∀ A : VietorisCloseds (OnePoint D),
      (OnePoint.infty : OnePoint D) ∉ (A : Set (OnePoint D)) →
      (A : Set (OnePoint D)).Finite := fun A hA_not ↦ by
    have hpre_fin : (((↑) : D → OnePoint D) ⁻¹' (A : Set (OnePoint D))).Finite :=
      ((OnePoint.isClosed_iff_of_notMem hA_not).mp A.isClosed |>.2).finite_of_discrete
    have himg : ((↑) : D → OnePoint D) '' (((↑) : D → OnePoint D) ⁻¹' (A : Set (OnePoint D))) =
        (A : Set (OnePoint D)) := by
      ext z; refine ⟨by rintro ⟨d, hd, rfl⟩; exact hd, fun hzA ↦ ?_⟩
      obtain ⟨d, rfl⟩ := OnePoint.ne_infty_iff_exists.mp fun h ↦ hA_not (h ▸ hzA)
      exact ⟨d, hzA, rfl⟩
    exact himg ▸ hpre_fin.image _
  have hstep : ∀ d : D, ∃ F_d : Set D, F_d.Finite ∧
      ∀ d' : D, d' ∉ F_d → ∃ hne : (d : OnePoint D) ≠ (d' : OnePoint D),
        (OnePoint.infty : OnePoint D) ∈
          ((φ ⟨((d : OnePoint D), (d' : OnePoint D)), mem_offDiag_iff.mpr hne⟩).1 :
            Set (OnePoint D)) := by
    intro d
    let p_d : offDiag (OnePoint D) :=
      ⟨((d : OnePoint D), OnePoint.infty), mem_offDiag_iff.mpr (OnePoint.coe_ne_infty d)⟩
    let B_d : VietorisCloseds (OnePoint D) := (φ p_d).2
    have hB_not : (OnePoint.infty : OnePoint D) ∉ (B_d : Set (OnePoint D)) := (hφ_spec p_d).2.2
    have hB_fin : (B_d : Set (OnePoint D)).Finite := hfin_of_notMem B_d hB_not
    let s_d : Finset (OnePoint D) := hB_fin.toFinset
    have hs_ne : s_d.Nonempty := by simpa [s_d] using B_d.nonempty
    have hB_eq : B_d = VietorisCloseds.finset s_d hs_ne := by
      apply SetLike.coe_injective; simp [s_d, VietorisCloseds.coe_finset]
    have hB_open : IsOpen ({B_d} : Set (VietorisCloseds (OnePoint D))) := by
      refine hB_eq ▸ VietorisCloseds.isOpen_singleton_finset_of_forall_isOpen_singleton hs_ne ?_
      intro x hx
      obtain ⟨e, rfl⟩ := OnePoint.ne_infty_iff_exists.mp fun h ↦
        hB_not (h ▸ hB_fin.mem_toFinset.mp hx)
      exact hiso_coe e
    have hpre_nhds : (fun p : offDiag (OnePoint D) ↦ (φ p).2) ⁻¹' {B_d} ∈ 𝓝 p_d :=
      (hB_open.preimage (continuous_snd.comp hφ_cont)).mem_nhds rfl
    rw [nhds_subtype, Filter.mem_comap, nhds_prod_eq] at hpre_nhds
    obtain ⟨t, ht_nhds, ht_sub⟩ := hpre_nhds
    rw [Filter.mem_prod_iff] at ht_nhds
    obtain ⟨U, hU_nhds, V, hV_nhds, hUV_sub⟩ := ht_nhds
    obtain ⟨V', hV'_sub, hV'_open, hV'_mem⟩ := mem_nhds_iff.mp hV_nhds
    have hV'_fin : (((↑) : D → OnePoint D) ⁻¹' V')ᶜ.Finite :=
      ((OnePoint.isOpen_iff_of_mem' hV'_mem).mp hV'_open |>.1).finite_of_discrete
    refine ⟨(((↑) : D → OnePoint D) ⁻¹' V')ᶜ ∪ {d}, hV'_fin.union (Set.finite_singleton d),
      fun d' hd' ↦ ?_⟩
    have hne : (d : OnePoint D) ≠ (d' : OnePoint D) :=
      fun h ↦ hd' (Or.inr (OnePoint.coe_injective h).symm)
    refine ⟨hne, ?_⟩
    have hd'_V' : (d' : OnePoint D) ∈ V' := by_contra fun hd'_not ↦ hd' (Or.inl hd'_not)
    let q : offDiag (OnePoint D) :=
      ⟨((d : OnePoint D), (d' : OnePoint D)), mem_offDiag_iff.mpr hne⟩
    have hφ2_eq : (φ q).2 = B_d := ht_sub (hUV_sub ⟨mem_of_mem_nhds hU_nhds, hV'_sub hd'_V'⟩)
    have hmem : (OnePoint.infty : OnePoint D) ∈ ((φ q).1 : Set (OnePoint D)) ∪ (φ q).2 :=
      (hφ_spec q).1 ▸ Set.mem_univ _
    exact hmem.resolve_right (hφ2_eq ▸ hB_not)
  choose F_of hF_fin hF_spec using hstep
  have : Uncountable D := not_countable_iff.mp hD
  let seq : ℕ → D := Infinite.natEmbedding D
  have hF_cnt : (⋃ n : ℕ, F_of (seq n)).Countable :=
    Set.countable_iUnion fun n ↦ (hF_fin (seq n)).countable
  have hex_d' : ∃ d' : D, d' ∉ ⋃ n : ℕ, F_of (seq n) := by
    by_contra! hcov
    exact hD (Set.countable_univ_iff.mp (Set.eq_univ_iff_forall.mpr hcov ▸ hF_cnt))
  obtain ⟨d', hd'⟩ := hex_d'
  have hmem_all : ∀ n : ℕ, ∃ hne : (seq n : OnePoint D) ≠ (d' : OnePoint D),
      (OnePoint.infty : OnePoint D) ∈
        ((φ ⟨((seq n : OnePoint D), (d' : OnePoint D)), mem_offDiag_iff.mpr hne⟩).1 :
          Set (OnePoint D)) :=
    fun n ↦ hF_spec (seq n) d' fun h ↦ hd' (Set.mem_iUnion.mpr ⟨n, h⟩)
  choose hne_n hinf_n using hmem_all
  have hseq_tend : Tendsto (fun n : ℕ ↦ (seq n : OnePoint D)) atTop (𝓝 OnePoint.infty) := by
    have ht1 : Tendsto seq atTop cofinite :=
      Nat.cofinite_eq_atTop ▸ (Infinite.natEmbedding D).injective.tendsto_cofinite
    have ht2 : Tendsto ((↑) : D → OnePoint D) cofinite (𝓝 OnePoint.infty) := by
      simpa [Filter.coclosedCompact_eq_cocompact, Filter.cocompact_eq_cofinite] using
        (OnePoint.tendsto_coe_infty (X := D))
    exact ht2.comp ht1
  let p_inf : offDiag (OnePoint D) :=
    ⟨(OnePoint.infty, (d' : OnePoint D)), mem_offDiag_iff.mpr (OnePoint.infty_ne_coe d')⟩
  let p_seq : ℕ → offDiag (OnePoint D) := fun n ↦
    ⟨((seq n : OnePoint D), (d' : OnePoint D)), mem_offDiag_iff.mpr (hne_n n)⟩
  have hφ1_tend : Tendsto (fun n ↦ (φ (p_seq n)).1) atTop (𝓝 (φ p_inf).1) :=
    (continuous_fst.comp hφ_cont).continuousAt.tendsto.comp
      (tendsto_subtype_rng.mpr (hseq_tend.prodMk_nhds tendsto_const_nhds))
  have hW_mem : NonemptyCloseds.VietorisSubspace.upperOpen ({OnePoint.infty}ᶜ) ∈
      𝓝 (φ p_inf).1 := by
    refine (NonemptyCloseds.VietorisSubspace.isOpen_upperOpen
      OnePoint.isClosed_infty.isOpen_compl).mem_nhds ?_
    rw [NonemptyCloseds.VietorisSubspace.mem_upperOpen_iff, Set.subset_compl_singleton_iff]
    exact (hφ_spec p_inf).2.1
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hφ1_tend hW_mem)
  have hmemN := hN N le_rfl
  rw [NonemptyCloseds.VietorisSubspace.mem_upperOpen_iff, Set.subset_compl_singleton_iff] at hmemN
  exact hmemN (hinf_n N)

end CT1NotCT2

end Papers.arxiv_2608_13086

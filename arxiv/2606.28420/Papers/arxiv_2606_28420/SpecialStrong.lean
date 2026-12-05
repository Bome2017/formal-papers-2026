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

public import PaperLib.AlgebraicGeometry.AnalyticMinimalModel.ExtremalContraction
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2606_28420.Characterizations
public import Papers.arxiv_2606_28420.StrongTree

import PaperLib.Geometry.Convex.PolyhedralCone.AdjacentRays
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Set.Card

/-!
# Special Strong Affine Semigroups

Formalizes Section 6 (`\label{sec:sss}`, lines 436–525) of *A note on strong affine semigroups*
(`arXiv:2606.28420`):

1. `IsSpecialStrong` (Definition `\ref{definitionspecialStrong}`), `IsSpecialStrong.isStrong`, and
   `bigSemigroup_isSpecialStrong`.
2. Affine MED-semigroup characterizations via extremal multiplicities `extMultSet`
   (Proposition `\ref{prop:MED-NS}`).
3. Minimal-generator and Apéry-set characterizations `isSpecialStrong_iff_forall_extraGens` and
   `isSpecialStrong_iff_apSet_multSet` (Propositions `\ref{caracterizacion_EMED}` and lines
   464–472).
4. The semigroup `shiftUnionZero E S = (E + S) ∪ {0}` and its properties (Lemma, Corollary, and
   Theorem at lines 476–490).
5. Minimal-generator removal lemmas and Frobenius adjunction property for special strong
   semigroups (Lemmas `\ref{MEDUnionFrob}`, `\ref{MEDSistMin_S_menos_a}`, `\ref{SmenosXMED}`).

## Source correspondence

- `Strong_arXiv.tex`, Section 6, lines 436–525.

## Formalization Notes

None for this module.
-/

public section

namespace Papers.arxiv_2606_28420

open Algebra Function PointedCone

/-! ### Special Strong Semigroups and $R(E)$ -/

section DefinitionAndBasic

/-- Definition `\ref{definitionspecialStrong}`: `S` is a special strong affine semigroup if for all
nonzero `x, y ∈ S`, there exists `e ∈ multSet S` such that `x + y - e ∈ S`. -/
def IsSpecialStrong {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) : Prop :=
  ∀ x ∈ S, x ≠ 0 → ∀ y ∈ S, y ≠ 0 → ∃ e ∈ multSet S, leMonoid S e (x + y)

theorem isSpecialStrong_def {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) :
    IsSpecialStrong S =
      (∀ x ∈ S, x ≠ 0 → ∀ y ∈ S, y ≠ 0 → ∃ e ∈ multSet S, leMonoid S e (x + y)) := by
  rw [IsSpecialStrong]

lemma isSpecialStrong_iff {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} :
    IsSpecialStrong S ↔
      ∀ x ∈ S, x ≠ 0 → ∀ y ∈ S, y ≠ 0 → ∃ e ∈ multSet S, leMonoid S e (x + y) := by
  rw [isSpecialStrong_def]

theorem IsSpecialStrong.isStrong {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)}
    (h : IsSpecialStrong S) : IsStrong S := by
  rw [isStrong_iff]
  intro x hx hx0 y hy hy0 _
  exact (isSpecialStrong_iff.mp h) x hx hx0 y hy hy0

theorem bigSemigroup_isSpecialStrong {p : ℕ} {E : Set (Fin p → ℕ)} (hE : IsIncomparable E) :
    IsSpecialStrong (bigSemigroup E) := by
  rw [isSpecialStrong_iff]
  intro x hx hx0 y hy hy0
  rw [multSet_bigSemigroup hE]
  rcases mem_bigSemigroup_iff.mp hx with rfl | ⟨e₁, he₁, d₁, hd₁, rfl⟩
  · exact (hx0 rfl).elim
  rcases mem_bigSemigroup_iff.mp hy with rfl | ⟨e₂, he₂, d₂, hd₂, rfl⟩
  · exact (hy0 rfl).elim
  refine ⟨e₁, he₁, leMonoid_iff.mpr ⟨e₂ + (d₁ + d₂), ?_, ?_⟩⟩
  · exact mem_bigSemigroup_iff.mpr
      (Or.inr ⟨e₂, he₂, d₁ + d₂, (intCone E).add_mem hd₁ hd₂, rfl⟩)
  · abel

end DefinitionAndBasic

/-! ### Extremal Multiplicities and Affine MED-Semigroups -/

section MEDSemigroups

/-- The set $E \cap \Omega$ of extremal-ray multiplicities of `S`, consisting of multiplicities
`e ∈ multSet S` whose ray `ℚ ∙₊ natToRat p e` is an extremal ray of `ratCone (S : Set _)`. -/
def extMultSet {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) : Set (Fin p → ℕ) :=
  {e ∈ multSet S | (ratCone (S : Set (Fin p → ℕ))).IsExtremalRay (ℚ ∙₊ natToRat p e)}

theorem extMultSet_def {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) :
    extMultSet S =
      {e ∈ multSet S | (ratCone (S : Set (Fin p → ℕ))).IsExtremalRay (ℚ ∙₊ natToRat p e)} := by
  rw [extMultSet]

lemma mem_extMultSet_iff {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} {e : Fin p → ℕ} :
    e ∈ extMultSet S ↔
      e ∈ multSet S ∧ (ratCone (S : Set (Fin p → ℕ))).IsExtremalRay (ℚ ∙₊ natToRat p e) := by
  rw [extMultSet_def, Set.mem_sep_iff]

theorem extMultSet_subset_multSet {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) :
    extMultSet S ⊆ multSet S := fun _ h ↦ (mem_extMultSet_iff.mp h).1

theorem finite_extMultSet {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG) :
    (extMultSet S).Finite :=
  (finite_multSet hS).subset (extMultSet_subset_multSet S)

theorem ratCone_extMultSet_eq {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG) :
    ratCone (extMultSet S) = ratCone (S : Set (Fin p → ℕ)) := by
  refine le_antisymm (ratCone_mono (extMultSet_subset_multSet S |>.trans (multSet_subset S))) ?_
  let C := ratCone (S : Set (Fin p → ℕ))
  have hcone : intCone (multSet S) = intCone (S : Set (Fin p → ℕ)) := intCone_multSet_eq hS
  have hC_eq : C = ratCone (multSet S) := by
    refine le_antisymm ?_ (ratCone_mono (multSet_subset S))
    change ratCone (S : Set (Fin p → ℕ)) ≤ ratCone (multSet S)
    rw [ratCone_def, PointedCone.hull, Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    exact mem_intCone_iff_mem_ratCone.mp (hcone ▸ subset_intCone hs)
  have hC_fg : C.FG := hC_eq ▸ ratCone_fg (finite_multSet hS)
  have hC_sal : (C : ConvexCone ℚ (Fin p → ℚ)).Salient := ratCone_salient _
  obtain ⟨s, hs_ext, hs_eq⟩ := PointedCone.FG.eq_hull_extremalRayGens hC_fg hC_sal
  change C ≤ ratCone (extMultSet S)
  rw [hs_eq, PointedCone.hull, Submodule.span_le]
  intro v hv
  have hray_gen : C.IsExtremalRayGen v := hs_ext v hv
  have hray_ext : C.IsExtremalRay (ℚ ∙₊ v) := hray_gen.isExtremalRay
  obtain ⟨x, hx_supp, hcsum⟩ := Submodule.mem_span_set.mp (by
    have hmem : v ∈ C := hray_gen.mem
    rw [hC_eq, ratCone_def] at hmem
    exact hmem)
  have hex : ∃ u ∈ x.support, u ≠ 0 ∧ (x u : ℚ) ≠ 0 := by
    by_contra hno
    push Not at hno
    refine hray_gen.ne_zero (hcsum.symm.trans (Finset.sum_eq_zero fun u hu ↦ ?_))
    dsimp only
    by_cases hu0 : u = 0
    · simp [hu0]
    · rw [← Nonneg.coe_smul, hno u hu hu0, zero_smul]
  obtain ⟨u, hu_supp, hu0, hxu⟩ := hex
  obtain ⟨e, he_mult, rfl⟩ := hx_supp hu_supp
  have hsum_eq : (x (natToRat p e) : ℚ) • natToRat p e +
      ∑ w ∈ x.support.erase (natToRat p e), (x w : ℚ) • w = v := by
    rw [← hcsum, Finsupp.sum, ← Finset.add_sum_erase _ _ hu_supp]
    rfl
  have hrest : (∑ w ∈ x.support.erase (natToRat p e), (x w : ℚ) • w) ∈ C := by
    rw [hC_eq, ratCone_def]
    exact (PointedCone.hull ℚ _).sum_mem fun w hw ↦
      (PointedCone.hull ℚ _).smul_mem (x w).2
        (PointedCone.subset_hull (hx_supp (Finset.mem_of_mem_erase hw)))
  have heC : natToRat p e ∈ C :=
    mem_intCone_iff_mem_ratCone.mp (subset_intCone (multSet_subset S he_mult))
  obtain ⟨q, hq0, hqe⟩ := PointedCone.mem_hull_singleton.mp
    (hray_gen.isFaceOf.mem_of_smul_add_mem heC hrest
      (lt_of_le_of_ne (x (natToRat p e)).2 (Ne.symm hxu))
      (hsum_eq ▸ PointedCone.subset_hull rfl))
  have hqpos : 0 < q := lt_of_le_of_ne hq0 fun h0 ↦ hu0 (by simpa [← h0] using hqe.symm)
  have hray_e : (ℚ ∙₊ v) = (ℚ ∙₊ natToRat p e) := by
    rw [← hqe, PointedCone.hull_singleton_smul_of_pos hqpos]
  have he_ext : e ∈ extMultSet S := mem_extMultSet_iff.mpr ⟨he_mult, hray_e ▸ hray_ext⟩
  have hv_in : v ∈ (ℚ ∙₊ natToRat p e) := hray_e ▸ PointedCone.subset_hull rfl
  rw [ratCone_def, PointedCone.hull]
  exact (Submodule.span_le.mpr (fun _ h ↦ h ▸ PointedCone.subset_hull ⟨e, he_ext, rfl⟩)) hv_in

theorem intCone_extMultSet_eq {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG) :
    intCone (extMultSet S) = intCone (S : Set (Fin p → ℕ)) := by
  rw [intCone_eq_ratCone_latticePoints, intCone_eq_ratCone_latticePoints, ratCone_extMultSet_eq hS]

theorem finite_apSet_extMultSet {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG) :
    (apSet S (extMultSet S)).Finite :=
  finite_apSet_of_intCone_eq hS (extMultSet_subset_multSet S |>.trans (multSet_subset S))
    (intCone_extMultSet_eq hS)

/-- An affine semigroup `S` is an affine MED-semigroup (`G-T-V25_MED` / Proposition
`\ref{prop:MED-NS}`) if `#(msg(S)) + 1 = #(Ap(S, E ∩ Ω)) + #(E ∩ Ω)`. -/
def IsMEDSemigroup {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (hS : S.FG) : Prop :=
  (msg S hS).card + 1 =
    (finite_apSet_extMultSet hS).toFinset.card + (finite_extMultSet hS).toFinset.card

theorem isMEDSemigroup_def {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (hS : S.FG) :
    IsMEDSemigroup S hS =
      ((msg S hS).card + 1 =
        (finite_apSet_extMultSet hS).toFinset.card + (finite_extMultSet hS).toFinset.card) := by
  rw [IsMEDSemigroup]

private lemma msgSet_sdiff_extMultSet_union_zero_subset_apSet {p : ℕ}
    (S : AddSubmonoid (Fin p → ℕ)) :
    (msgSet S \ extMultSet S) ∪ {0} ⊆ apSet S (extMultSet S) := by
  rintro x (⟨hx_msg, hx_not_ext⟩ | rfl)
  · refine mem_apSet_iff.mpr ⟨msgSet_subset S hx_msg, fun m hm hmle ↦ ?_⟩
    have hm_m := mem_multSet_iff.mp (extMultSet_subset_multSet S hm)
    have hmeq : m = x := (mem_msgSet_iff.mp hx_msg).2.2 m hm_m.1 hm_m.2.1 hmle
    exact hx_not_ext (hmeq ▸ hm)
  · exact zero_mem_apSet fun h0 ↦ (mem_multSet_iff.mp (extMultSet_subset_multSet S h0)).2.1 rfl

/-- Proposition `\ref{prop:MED-NS}` (`G-T-V25_MED`): TFAE for `S`:
(1) `IsMEDSemigroup S hS`,
(2) `apSet S (extMultSet S) = (msgSet S \ extMultSet S) ∪ {0}`,
(3) `∀ x ∈ S, x ≠ 0 → ∀ y ∈ S, y ≠ 0 → ∃ m ∈ extMultSet S, leMonoid S m (x + y)`. -/
theorem tfae_isMEDSemigroup {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG) :
    List.TFAE [
      IsMEDSemigroup S hS,
      apSet S (extMultSet S) = (msgSet S \ extMultSet S) ∪ {0},
      ∀ x ∈ S, x ≠ 0 → ∀ y ∈ S, y ≠ 0 → ∃ m ∈ extMultSet S, leMonoid S m (x + y)
    ] := by
  classical
  have hsub_ext : (finite_extMultSet hS).toFinset ⊆ msg S hS := fun e he ↦
    (mem_msg_iff hS).mpr (multSet_subset_msgSet S (extMultSet_subset_multSet S
      ((finite_extMultSet hS).mem_toFinset.mp he)))
  have hzero_not : (0 : Fin p → ℕ) ∉ msg S hS \ (finite_extMultSet hS).toFinset := fun h ↦
    zero_notMem_msgSet S ((mem_msg_iff hS).mp (Finset.mem_sdiff.mp h).1)
  have hsub_fin : (msg S hS \ (finite_extMultSet hS).toFinset) ∪ {0} ⊆
      (finite_apSet_extMultSet hS).toFinset := by
    intro x hx
    rw [Set.Finite.mem_toFinset]
    apply msgSet_sdiff_extMultSet_union_zero_subset_apSet
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton,
      Set.Finite.mem_toFinset] at hx
    rcases hx with ⟨hx1, hx2⟩ | rfl
    · exact Or.inl ⟨(mem_msg_iff hS).mp hx1, hx2⟩
    · exact Or.inr rfl
  have hcard_lhs : (msg S hS).card + 1 =
      ((msg S hS \ (finite_extMultSet hS).toFinset) ∪ {0}).card +
        (finite_extMultSet hS).toFinset.card := by
    rw [Finset.union_singleton, Finset.card_insert_of_notMem hzero_not,
      Finset.card_sdiff_of_subset hsub_ext]
    have hle : (finite_extMultSet hS).toFinset.card ≤ (msg S hS).card :=
      Finset.card_le_card hsub_ext
    omega
  tfae_have 1 ↔ 2 := by
    rw [isMEDSemigroup_def, hcard_lhs]
    constructor
    · intro hcard
      have hcard_eq : ((msg S hS \ (finite_extMultSet hS).toFinset) ∪ {0}).card =
          (finite_apSet_extMultSet hS).toFinset.card := by omega
      have hfin_eq : (msg S hS \ (finite_extMultSet hS).toFinset) ∪ {0} =
          (finite_apSet_extMultSet hS).toFinset :=
        Finset.eq_of_subset_of_card_le hsub_fin hcard_eq.ge
      have := congrArg (fun t : Finset (Fin p → ℕ) ↦ (t : Set (Fin p → ℕ))) hfin_eq.symm
      simpa [coe_msg, Set.Finite.coe_toFinset] using this
    · intro heq
      have hfin_eq : (msg S hS \ (finite_extMultSet hS).toFinset) ∪ {0} =
          (finite_apSet_extMultSet hS).toFinset := by
        ext x
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton,
          Set.Finite.mem_toFinset]
        have hx_iff := Set.ext_iff.mp heq.symm x
        rw [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff] at hx_iff
        simpa [coe_msg, or_comm] using hx_iff
      rw [← hfin_eq]
  tfae_have 2 → 3 := by
    intro hap x hx hx0 y hy hy0
    by_contra hno
    push Not at hno
    have hxy_ap : x + y ∈ apSet S (extMultSet S) := mem_apSet_iff.mpr ⟨S.add_mem hx hy, hno⟩
    rw [hap] at hxy_ap
    rcases hxy_ap with ⟨hxy_msg, _⟩ | hxy0
    · have hxeq : x = x + y := (mem_msgSet_iff.mp hxy_msg).2.2 x hx hx0
        (leMonoid_iff.mpr ⟨y, hy, rfl⟩)
      exact hy0 (add_left_cancel (a := x) (by rw [← hxeq, add_zero]))
    · exact hx0 (funext fun i ↦ (Nat.add_eq_zero_iff.mp (congrFun hxy0 i)).1)
  tfae_have 3 → 2 := by
    intro hmed
    refine Set.Subset.antisymm (fun x hx ↦ ?_) (msgSet_sdiff_extMultSet_union_zero_subset_apSet S)
    by_cases hx0 : x = 0
    · exact Or.inr hx0
    rw [mem_apSet_iff] at hx
    refine Or.inl ⟨?_, fun hext ↦ hx.2 x hext (leMonoid_refl S x)⟩
    rw [mem_msgSet_iff]
    refine ⟨hx.1, hx0, fun y hyS hy0 hyx ↦ ?_⟩
    by_contra hy_ne
    obtain ⟨z, hzS, hyz⟩ := leMonoid_iff.mp hyx
    have hz0 : z ≠ 0 := fun h0 ↦ hy_ne (by simpa [h0] using hyz)
    obtain ⟨m, hm_ext, hmz⟩ := hmed y hyS hy0 z hzS hz0
    exact hx.2 m hm_ext (hyz ▸ hmz)
  tfae_finish

theorem IsMEDSemigroup.isSpecialStrong {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} {hS : S.FG}
    (h : IsMEDSemigroup S hS) : IsSpecialStrong S := by
  have hmed := ((tfae_isMEDSemigroup hS).out 1 3).mp h
  rw [isSpecialStrong_iff]
  intro x hx hx0 y hy hy0
  obtain ⟨m, hm_ext, hle⟩ := hmed x hx hx0 y hy hy0
  exact ⟨m, extMultSet_subset_multSet S hm_ext, hle⟩

end MEDSemigroups

/-! ### Minimal Generator and Apéry Set Characterizations -/

section Characterizations

private lemma exists_msg_add_rem {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    {x : Fin p → ℕ} (hx : x ∈ S) (hx0 : x ≠ 0) :
    ∃ g ∈ msgSet S, ∃ s ∈ S, g + s = x := by
  have hx_cl : x ∈ AddSubmonoid.closure (msgSet S) := by rwa [closure_msgSet_eq hS]
  induction hx_cl using AddSubmonoid.closure_induction with
  | mem y hy => exact ⟨y, hy, 0, S.zero_mem, add_zero y⟩
  | zero => exact (hx0 rfl).elim
  | add a b ha hb iha ihb =>
    by_cases ha0 : a = 0
    · subst ha0; rw [zero_add] at hx0 ⊢; exact ihb (by rwa [← closure_msgSet_eq hS]) hx0
    obtain ⟨g, hg, s, hs, hgs⟩ := iha (by rw [← closure_msgSet_eq hS]; exact ha) ha0
    have hbS : b ∈ S := by rw [← closure_msgSet_eq hS]; exact hb
    exact ⟨g, hg, s + b, S.add_mem hs hbS, by rw [← add_assoc, hgs]⟩

/-- Proposition `\ref{caracterizacion_EMED}`: for finitely generated `S`, `S` is special strong iff
for any `a₁, a₂ ∈ A`, there exists `e ∈ E` with `a₁ + a₂ - e ∈ S`. -/
theorem isSpecialStrong_iff_forall_extraGens {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG) :
    IsSpecialStrong S ↔
      ∀ a₁ ∈ extraGensSet S, ∀ a₂ ∈ extraGensSet S, ∃ e ∈ multSet S, leMonoid S e (a₁ + a₂) := by
  rw [isSpecialStrong_iff]
  constructor
  · intro h a₁ ha₁ a₂ ha₂
    have ha₁_msg := mem_msgSet_iff.mp (mem_extraGensSet_iff.mp ha₁).1
    have ha₂_msg := mem_msgSet_iff.mp (mem_extraGensSet_iff.mp ha₂).1
    exact h a₁ ha₁_msg.1 ha₁_msg.2.1 a₂ ha₂_msg.1 ha₂_msg.2.1
  · intro h x hx hx0 y hy hy0
    obtain ⟨g₁, hg₁_msg, s₁, hs₁S, hgs₁⟩ := exists_msg_add_rem hS hx hx0
    by_cases hg₁_mult : g₁ ∈ multSet S
    · exact ⟨g₁, hg₁_mult, leMonoid_iff.mpr ⟨s₁ + y, S.add_mem hs₁S hy,
        by rw [← add_assoc, hgs₁]⟩⟩
    obtain ⟨g₂, hg₂_msg, s₂, hs₂S, hgs₂⟩ := exists_msg_add_rem hS hy hy0
    by_cases hg₂_mult : g₂ ∈ multSet S
    · exact ⟨g₂, hg₂_mult, leMonoid_iff.mpr ⟨x + s₂, S.add_mem hx hs₂S,
        by rw [add_left_comm, hgs₂]⟩⟩
    obtain ⟨e, he_mult, hle⟩ := h g₁ (mem_extraGensSet_iff.mpr ⟨hg₁_msg, hg₁_mult⟩)
      g₂ (mem_extraGensSet_iff.mpr ⟨hg₂_msg, hg₂_mult⟩)
    obtain ⟨u, huS, hue⟩ := leMonoid_iff.mp hle
    refine ⟨e, he_mult, leMonoid_iff.mpr ⟨u + s₁ + s₂,
      S.add_mem (S.add_mem huS hs₁S) hs₂S, ?_⟩⟩
    calc
      e + (u + s₁ + s₂) = (e + u) + s₁ + s₂ := by abel
      _ = (g₁ + g₂) + s₁ + s₂ := by rw [hue]
      _ = (g₁ + s₁) + (g₂ + s₂) := by abel
      _ = x + y := by rw [hgs₁, hgs₂]

/-- Proposition (lines 464–472): `S` is special strong iff `Ap(S, E) = A ∪ {0}`
(no extra uniqueness hypothesis is needed here!). -/
theorem isSpecialStrong_iff_apSet_multSet {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} :
    IsSpecialStrong S ↔ apSet S (multSet S) = extraGensSet S ∪ {0} := by
  constructor
  · intro h
    obtain ⟨B, hB_sub, hap_eq⟩ := apSet_multSet_eq_of_isStrong h.isStrong
    have hB_empty : B = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun b hb ↦ ?_
      obtain ⟨a, haA, rfl⟩ := hB_sub hb
      have ha_msg := mem_msgSet_iff.mp (mem_extraGensSet_iff.mp haA).1
      obtain ⟨e, he_mult, hle⟩ := (isSpecialStrong_iff.mp h) a ha_msg.1 ha_msg.2.1
        a ha_msg.1 ha_msg.2.1
      rw [← two_nsmul] at hle
      exact (mem_apSet_iff.mp (hap_eq ▸ Or.inl (Or.inr hb))).2 e he_mult hle
    rw [hap_eq, hB_empty, Set.union_empty]
  · intro hap
    rw [isSpecialStrong_iff]
    intro x hx hx0 y hy hy0
    by_contra hno
    push Not at hno
    have hxy_ap : x + y ∈ apSet S (multSet S) := mem_apSet_iff.mpr ⟨S.add_mem hx hy, hno⟩
    rw [hap] at hxy_ap
    rcases hxy_ap with hxyA | hxy0
    · have hxeq : x = x + y := (mem_msgSet_iff.mp (mem_extraGensSet_iff.mp hxyA).1).2.2 x hx hx0
        (leMonoid_iff.mpr ⟨y, hy, rfl⟩)
      exact hy0 (add_left_cancel (a := x) (by rw [← hxeq, add_zero]))
    · exact hx0 (funext fun i ↦ (Nat.add_eq_zero_iff.mp (congrFun hxy0 i)).1)

end Characterizations

/-! ### The Semigroup $(E + S) \cup \{0\}$ -/

section ShiftUnionZero

/-- The additive submonoid `(E + S) ∪ {0}` for `E ⊆ S`. -/
def shiftUnionZero {p : ℕ} (E : Set (Fin p → ℕ)) (S : AddSubmonoid (Fin p → ℕ))
    (hES : E ⊆ (S : Set (Fin p → ℕ))) : AddSubmonoid (Fin p → ℕ) where
  carrier := {0} ∪ {x | ∃ e ∈ E, ∃ s ∈ S, x = e + s}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro x y (rfl | ⟨e₁, he₁, s₁, hs₁, rfl⟩) (rfl | ⟨e₂, he₂, s₂, hs₂, rfl⟩)
    · exact Or.inl rfl
    · rw [zero_add]; exact Or.inr ⟨e₂, he₂, s₂, hs₂, rfl⟩
    · rw [add_zero]; exact Or.inr ⟨e₁, he₁, s₁, hs₁, rfl⟩
    · refine Or.inr ⟨e₁, he₁, s₁ + (e₂ + s₂), S.add_mem hs₁ (S.add_mem (hES he₂) hs₂), ?_⟩
      abel

theorem shiftUnionZero_def {p : ℕ} (E : Set (Fin p → ℕ)) (S : AddSubmonoid (Fin p → ℕ))
    (hES : E ⊆ (S : Set (Fin p → ℕ))) :
    (shiftUnionZero E S hES : Set (Fin p → ℕ)) =
      {0} ∪ {x | ∃ e ∈ E, ∃ s ∈ S, x = e + s} := by
  rw [shiftUnionZero]; rfl

lemma mem_shiftUnionZero_iff {p : ℕ} {E : Set (Fin p → ℕ)} {S : AddSubmonoid (Fin p → ℕ)}
    {hES : E ⊆ (S : Set (Fin p → ℕ))} {x : Fin p → ℕ} :
    x ∈ shiftUnionZero E S hES ↔ x = 0 ∨ ∃ e ∈ E, ∃ s ∈ S, x = e + s := by
  rw [← SetLike.mem_coe, shiftUnionZero_def]; rfl

theorem shiftUnionZero_le {p : ℕ} (E : Set (Fin p → ℕ)) (S : AddSubmonoid (Fin p → ℕ))
    (hES : E ⊆ (S : Set (Fin p → ℕ))) : shiftUnionZero E S hES ≤ S := by
  intro x hx
  rcases mem_shiftUnionZero_iff.mp hx with rfl | ⟨e, he, s, hs, rfl⟩
  · exact S.zero_mem
  · exact S.add_mem (hES he) hs

theorem subset_shiftUnionZero {p : ℕ} (E : Set (Fin p → ℕ)) (S : AddSubmonoid (Fin p → ℕ))
    (hES : E ⊆ (S : Set (Fin p → ℕ))) : E ⊆ (shiftUnionZero E S hES : Set (Fin p → ℕ)) :=
  fun e he ↦ mem_shiftUnionZero_iff.mpr (Or.inr ⟨e, he, 0, S.zero_mem, (add_zero e).symm⟩)

private lemma intCone_shiftUnionZero_eq {p : ℕ} {E : Set (Fin p → ℕ)}
    {S : AddSubmonoid (Fin p → ℕ)} (hES : E ⊆ (S : Set (Fin p → ℕ)))
    (hcone : intCone E = intCone (S : Set (Fin p → ℕ))) :
    intCone (shiftUnionZero E S hES : Set (Fin p → ℕ)) = intCone (S : Set (Fin p → ℕ)) :=
  le_antisymm (intCone_mono (SetLike.coe_subset_coe.mpr (shiftUnionZero_le E S hES)))
    (hcone ▸ intCone_mono (subset_shiftUnionZero E S hES))

/-- Lemma (lines 476–478): if `S` is finitely generated, `E ⊆ S` is incomparable, and
`intCone E = intCone S`, then `T = shiftUnionZero E S hES` is finitely generated (affine) with
`intCone T = intCone S`, `multSet T = E`, `IsSpecialStrong T`,
`gaps T = gaps S ∪ (apSet S E \ {0})`, and `Disjoint (gaps S) (apSet S E \ {0})`. -/
theorem prop_shiftUnionZero {p : ℕ} {E : Set (Fin p → ℕ)} {S : AddSubmonoid (Fin p → ℕ)}
    (hS : S.FG) (hE : IsIncomparable E) (hES : E ⊆ (S : Set (Fin p → ℕ)))
    (hcone : intCone E = intCone (S : Set (Fin p → ℕ))) :
    (shiftUnionZero E S hES).FG ∧
    intCone (shiftUnionZero E S hES : Set (Fin p → ℕ)) = intCone (S : Set (Fin p → ℕ)) ∧
    multSet (shiftUnionZero E S hES) = E ∧
    IsSpecialStrong (shiftUnionZero E S hES) ∧
    gaps (shiftUnionZero E S hES) = gaps S ∪ (apSet S E \ {0}) ∧
    Disjoint (gaps S) (apSet S E \ {0}) := by
  let T := shiftUnionZero E S hES
  have hT_cone : intCone (T : Set (Fin p → ℕ)) = intCone (S : Set (Fin p → ℕ)) :=
    intCone_shiftUnionZero_eq hES hcone
  have hT_mult : multSet T = E := by
    ext e
    rw [mem_multSet_iff, hT_cone, ← hcone]
    constructor
    · rintro ⟨heT, he0, hmin⟩
      rcases mem_shiftUnionZero_iff.mp heT with rfl | ⟨e', he', s, hs, rfl⟩
      · exact (he0 rfl).elim
      have he'T : e' ∈ T := subset_shiftUnionZero E S hES he'
      have he'0 : e' ≠ 0 := (isIncomparable_iff.mp hE).2.1 e' he'
      have hs_cone : s ∈ intCone E := hcone ▸ subset_intCone hs
      have he'_eq : e' = e' + s := hmin e' he'T he'0 (leMonoid_iff.mpr ⟨s, hs_cone, rfl⟩)
      have hs0 : s = 0 := (add_left_cancel (a := e') (by rw [← he'_eq, add_zero])).symm
      simpa [hs0] using he'
    · intro heE
      refine ⟨subset_shiftUnionZero E S hES heE, (isIncomparable_iff.mp hE).2.1 e heE, ?_⟩
      intro y hyT hy0 hye
      rcases mem_shiftUnionZero_iff.mp hyT with rfl | ⟨e', he', s, hs, rfl⟩
      · exact (hy0 rfl).elim
      have hs_cone : s ∈ intCone E := hcone ▸ subset_intCone hs
      obtain ⟨c, hc_cone, hce⟩ := leMonoid_iff.mp hye
      have he'e : leMonoid (intCone E) e' e :=
        leMonoid_iff.mpr ⟨s + c, (intCone E).add_mem hs_cone hc_cone, by rw [← add_assoc, hce]⟩
      have he'_eq := (isIncomparable_iff.mp hE).2.2 e' he' e heE he'e
      subst he'_eq
      have hzero : s + c = 0 := add_left_cancel (a := e') (by rw [← add_assoc, hce, add_zero])
      have hs0 : s = 0 := funext fun i ↦ (Nat.add_eq_zero_iff.mp (congrFun hzero i)).1
      rw [hs0, add_zero]
  have hT_ss : IsSpecialStrong T := by
    rw [isSpecialStrong_iff]
    intro x hx hx0 y hy hy0
    rw [hT_mult]
    rcases mem_shiftUnionZero_iff.mp hx with rfl | ⟨e₁, he₁, s₁, hs₁, rfl⟩
    · exact (hx0 rfl).elim
    rcases mem_shiftUnionZero_iff.mp hy with rfl | ⟨e₂, he₂, s₂, hs₂, rfl⟩
    · exact (hy0 rfl).elim
    refine ⟨e₁, he₁, leMonoid_iff.mpr ⟨e₂ + (s₁ + s₂), ?_, ?_⟩⟩
    · exact mem_shiftUnionZero_iff.mpr (Or.inr ⟨e₂, he₂, s₁ + s₂, S.add_mem hs₁ hs₂, rfl⟩)
    · abel
  have hT_sdiff : (S : Set (Fin p → ℕ)) \ (T : Set (Fin p → ℕ)) = apSet S E \ {0} := by
    ext x
    simp only [Set.mem_sdiff, SetLike.mem_coe, mem_apSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxS, hxT⟩
      refine ⟨⟨hxS, fun e he hle ↦ ?_⟩, ?_⟩
      · obtain ⟨s, hs, hes⟩ := leMonoid_iff.mp hle
        exact hxT (mem_shiftUnionZero_iff.mpr (Or.inr ⟨e, he, s, hs, hes.symm⟩))
      · rintro rfl; exact hxT T.zero_mem
    · rintro ⟨⟨hxS, hnot⟩, hx0⟩
      refine ⟨hxS, fun h ↦ ?_⟩
      rcases mem_shiftUnionZero_iff.mp h with rfl | ⟨e, he, s, hs, rfl⟩
      · exact hx0 rfl
      · exact hnot e he (leMonoid_iff.mpr ⟨s, hs, rfl⟩)
  have hT_fg : T.FG := by
    refine fg_of_le_of_finite_sdiff (shiftUnionZero_le E S hES) hS ?_
    rw [hT_sdiff]
    exact (finite_apSet_of_intCone_eq hS hES hcone).subset Set.sdiff_subset
  have hT_gaps : gaps T = gaps S ∪ (apSet S E \ {0}) := by
    rw [← hT_sdiff]
    ext x
    simp only [Set.mem_union, mem_gaps_iff, hT_cone, Set.mem_sdiff, SetLike.mem_coe]
    constructor
    · rintro ⟨hxC, hxT⟩
      by_cases hxS : x ∈ S
      · exact Or.inr ⟨hxS, hxT⟩
      · exact Or.inl ⟨hxC, hxS⟩
    · rintro (⟨hxC, hxS⟩ | ⟨hxS, hxT⟩)
      · exact ⟨hxC, fun hxT ↦ hxS (shiftUnionZero_le E S hES hxT)⟩
      · exact ⟨subset_intCone hxS, hxT⟩
  have hdisj : Disjoint (gaps S) (apSet S E \ {0}) := by
    rw [← hT_sdiff, Set.disjoint_left]
    exact fun _ hxG hxS ↦ (mem_gaps_iff.mp hxG).2 hxS.1
  exact ⟨hT_fg, hT_cone, hT_mult, hT_ss, hT_gaps, hdisj⟩

/-- Corollary (lines 480–486): under the hypotheses of `prop_shiftUnionZero`,
`S` is a `C`-semigroup iff `shiftUnionZero E S hES` is, and
`(shiftUnionZero E S hES : Set _) = ((S : Set _) \ apSet S E) ∪ {0}`. -/
theorem isCSemigroup_iff_shiftUnionZero {p : ℕ} {E : Set (Fin p → ℕ)}
    {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG) (hE : IsIncomparable E)
    (hES : E ⊆ (S : Set (Fin p → ℕ))) (hcone : intCone E = intCone (S : Set (Fin p → ℕ))) :
    (IsCSemigroup S ↔ IsCSemigroup (shiftUnionZero E S hES)) ∧
      (shiftUnionZero E S hES : Set (Fin p → ℕ)) =
        ((S : Set (Fin p → ℕ)) \ apSet S E) ∪ {0} := by
  have ⟨hT_fg, _, _, _, hT_gaps, _⟩ := prop_shiftUnionZero hS hE hES hcone
  have hfin_ap : (apSet S E \ {0}).Finite :=
    (finite_apSet_of_intCone_eq hS hES hcone).subset Set.sdiff_subset
  have hT_fg_iff : IsCSemigroup S ↔ IsCSemigroup (shiftUnionZero E S hES) := by
    rw [isCSemigroup_iff, isCSemigroup_iff]
    constructor
    · rintro ⟨_, hfinS⟩
      exact ⟨hT_fg, hT_gaps ▸ hfinS.union hfin_ap⟩
    · rintro ⟨_, hfinT⟩
      exact ⟨hS, hfinT.subset (by rw [hT_gaps]; exact Set.subset_union_left)⟩
  have hT_set : (shiftUnionZero E S hES : Set (Fin p → ℕ)) =
      ((S : Set (Fin p → ℕ)) \ apSet S E) ∪ {0} := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
      mem_apSet_iff, mem_shiftUnionZero_iff]
    constructor
    · rintro (rfl | ⟨e, he, s, hs, rfl⟩)
      · exact Or.inr rfl
      · refine Or.inl ⟨S.add_mem (hES he) hs, fun ⟨_, hnot⟩ ↦ ?_⟩
        exact hnot e he (leMonoid_iff.mpr ⟨s, hs, rfl⟩)
    · rintro (⟨hxS, hnot⟩ | rfl)
      · push Not at hnot
        obtain ⟨e, he, hle⟩ := hnot hxS
        obtain ⟨s, hs, hes⟩ := leMonoid_iff.mp hle
        exact Or.inr ⟨e, he, s, hs, hes.symm⟩
      · exact Or.inl rfl
  exact ⟨hT_fg_iff, hT_set⟩

/-- Theorem (lines 488–490): for finitely generated `S`,
`S` is special strong iff `(multSet S + S) ∪ {0} = S \ extraGensSet S`. -/
theorem isSpecialStrong_iff_shiftUnionZero_eq {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)}
    (hS : S.FG) :
    IsSpecialStrong S ↔
      (shiftUnionZero (multSet S) S (multSet_subset S) : Set (Fin p → ℕ)) =
        (S : Set (Fin p → ℕ)) \ extraGensSet S := by
  have ⟨_, hset_eq⟩ := isCSemigroup_iff_shiftUnionZero hS (isIncomparable_multSet hS)
    (multSet_subset S) (intCone_multSet_eq hS)
  rw [hset_eq, isSpecialStrong_iff_apSet_multSet]
  constructor
  · intro hap
    rw [hap]
    ext x
    simp only [Set.mem_union, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff]
    constructor
    · rintro (⟨hxS, hnot⟩ | rfl)
      · exact ⟨hxS, fun hxA ↦ hnot (Or.inl hxA)⟩
      · exact ⟨S.zero_mem, fun hA ↦ (mem_msgSet_iff.mp (mem_extraGensSet_iff.mp hA).1).2.1 rfl⟩
    · rintro ⟨hxS, hxA⟩
      by_cases hx0 : x = 0
      · exact Or.inr hx0
      · exact Or.inl ⟨hxS, fun h ↦ h.elim (fun hA ↦ hxA hA) hx0⟩
  · intro heq
    refine Set.Subset.antisymm ?_
      (Set.union_subset (extraGensSet_subset_apSet_multSet S)
        (Set.singleton_subset_iff.mpr (zero_mem_apSet (zero_notMem_multSet S))))
    intro x hx_ap
    by_cases hx0 : x = 0
    · exact Or.inr hx0
    have hxS : x ∈ S := (mem_apSet_iff.mp hx_ap).1
    by_contra hxA
    have hnotA : x ∉ extraGensSet S := fun hA ↦ hxA (Or.inl hA)
    have hx_in : x ∈ ((S : Set (Fin p → ℕ)) \ extraGensSet S) := ⟨hxS, hnotA⟩
    rw [← heq] at hx_in
    rcases hx_in with ⟨_, hnot⟩ | h0
    · exact hnot hx_ap
    · exact hx0 h0

end ShiftUnionZero

/-! ### Frobenius Adjunction and Removal Conditions for Special Strong Semigroups -/

section SpecialStrongTreeProps

/-- Lemma `\ref{MEDUnionFrob}` (carrier-level statement): adjoining the Frobenius element `f`
of a special strong semigroup `S ⊊ bigSemigroup E` (where `f = max_m (R(E) \ S)`) preserves the
special strong property. -/
theorem insert_frob_isSpecialStrong {p : ℕ} {E : Set (Fin p → ℕ)}
    {m : MonomialOrder (Fin p)} {S : AddSubmonoid (Fin p → ℕ)} (hS : S ∈ ST E)
    (hSS : IsSpecialStrong S) (hne : S ≠ bigSemigroup E) :
    let f := fbVal m E S
    ∀ T : AddSubmonoid (Fin p → ℕ), (T : Set (Fin p → ℕ)) = (S : Set (Fin p → ℕ)) ∪ {f} →
      multSet T = E → IsSpecialStrong T := by
  intro f T hT_set hT_mult
  have hS_mult : multSet S = E := (mem_ST_iff.mp hS).2.2
  have hf_R : f ∈ bigSemigroup E := fbVal_mem_bigSemigroup_of_mem_ST m hS hne
  have hf_ne0 : f ≠ 0 := fbVal_ne_zero_of_mem_ST m hS hne
  rw [isSpecialStrong_iff]
  intro x hxT hx0 y hyT hy0
  rw [hT_mult]
  have hx' : x ∈ S ∨ x = f := by
    have : x ∈ (S : Set (Fin p → ℕ)) ∪ {f} := hT_set ▸ (SetLike.mem_coe.mpr hxT)
    simpa [Set.mem_union, Set.mem_singleton_iff, or_comm] using this
  have hy' : y ∈ S ∨ y = f := by
    have : y ∈ (S : Set (Fin p → ℕ)) ∪ {f} := hT_set ▸ (SetLike.mem_coe.mpr hyT)
    simpa [Set.mem_union, Set.mem_singleton_iff, or_comm] using this
  have hfrom_f : ∀ z ∈ T, z ≠ 0 → ∃ e ∈ E, leMonoid T e (f + z) := by
    intro z hzT hz0
    have hz_R : z ∈ bigSemigroup E := by
      have hz' : z ∈ S ∨ z = f := by
        have : z ∈ (S : Set (Fin p → ℕ)) ∪ {f} := hT_set ▸ (SetLike.mem_coe.mpr hzT)
        simpa [Set.mem_union, Set.mem_singleton_iff, or_comm] using this
      rcases hz' with hzS | rfl
      · exact le_bigSemigroup_of_mem_ST hS hzS
      · exact hf_R
    rcases mem_bigSemigroup_iff.mp hz_R with rfl | ⟨e, he, d, hd, rfl⟩
    · exact (hz0 rfl).elim
    rcases mem_bigSemigroup_iff.mp hf_R with hf0 | ⟨ef, hef, df, hdf, hf_eq⟩
    · exact (hf_ne0 hf0).elim
    have hsum_R' : f + d ∈ bigSemigroup E := by
      have : f + d = ef + (df + d) := by rw [hf_eq]; abel
      rw [this]
      exact mem_bigSemigroup_iff.mpr (Or.inr ⟨ef, hef, df + d, (intCone E).add_mem hdf hd, rfl⟩)
    refine ⟨e, he, leMonoid_iff.mpr ⟨f + d, ?_, by abel⟩⟩
    by_cases hd0 : d = 0
    · rw [hd0, add_zero]
      rw [← SetLike.mem_coe, hT_set]; exact Or.inr rfl
    · have hlt : monoLT m f (f + d) := monoLT_add_of_ne_zero m f hd0
      have hmemS : f + d ∈ S := mem_of_monoLT_fbVal m hS hsum_R' hlt
      rw [← SetLike.mem_coe, hT_set]; exact Or.inl hmemS
  rcases hx' with hxS | rfl
  · rcases hy' with hyS | rfl
    · obtain ⟨e, he, hle⟩ := (isSpecialStrong_iff.mp hSS) x hxS hx0 y hyS hy0
      rw [hS_mult] at he
      obtain ⟨s, hsS, hsum⟩ := leMonoid_iff.mp hle
      exact ⟨e, he, leMonoid_iff.mpr
        ⟨s, (by rw [← SetLike.mem_coe, hT_set]; exact Or.inl hsS), hsum⟩⟩
    · obtain ⟨e, he, hle⟩ := hfrom_f x hxT hx0
      rw [add_comm] at hle
      exact ⟨e, he, hle⟩
  · exact hfrom_f y hyT hy0

/-- Lemma `\ref{MEDSistMin_S_menos_a}`: if `S` is special strong and `a ∈ extraGensSet S`,
then `extraGensSet (S \ {a}) ⊆ (extraGensSet S \ {a}) ∪ (fun e ↦ a + e) '' multSet S`. -/
theorem extraGensSet_sdiffGenSubmonoid_subset_of_isSpecialStrong {p : ℕ}
    {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG) (hSS : IsSpecialStrong S)
    {a : Fin p → ℕ} (ha : a ∈ extraGensSet S) :
    extraGensSet (sdiffGenSubmonoid S (mem_extraGensSet_iff.mp ha).1) ⊆
      (extraGensSet S \ {a}) ∪ (fun e ↦ a + e) '' multSet S := by
  let ha_msg := (mem_extraGensSet_iff.mp ha).1
  have ha_m := mem_msgSet_iff.mp ha_msg
  have haS : a ∈ S := ha_m.1
  have ha0 : a ≠ 0 := ha_m.2.1
  let Sa := sdiffGenSubmonoid S ha_msg
  intro x hx
  have hx_msg := mem_msgSet_iff.mp (mem_extraGensSet_iff.mp hx).1
  have hx_not_mult := (mem_extraGensSet_iff.mp hx).2
  have hxSa : x ∈ Sa := hx_msg.1
  have hxS : x ∈ S := (mem_sdiffGenSubmonoid_iff ha_msg).mp hxSa |>.1
  have hxa : x ≠ a := (mem_sdiffGenSubmonoid_iff ha_msg).mp hxSa |>.2
  have hx0 : x ≠ 0 := hx_msg.2.1
  rw [multSet_sdiffGenSubmonoid hS ha] at hx_not_mult
  by_cases hx_in_msgS : x ∈ msgSet S
  · exact Or.inl ⟨mem_extraGensSet_iff.mpr ⟨hx_in_msgS, hx_not_mult⟩, hxa⟩
  · right
    rw [mem_msgSet_iff] at hx_in_msgS
    push Not at hx_in_msgS
    obtain ⟨u, huS, hu0, hux, hu_ne⟩ := hx_in_msgS hxS hx0
    obtain ⟨v, hvS, huv⟩ := leMonoid_iff.mp hux
    have hv0 : v ≠ 0 := fun h0 ↦ hu_ne (by simpa [h0] using huv)
    have h_one_a : u = a ∨ v = a := by
      by_contra hno
      push Not at hno
      have huSa : u ∈ Sa := (mem_sdiffGenSubmonoid_iff ha_msg).mpr ⟨huS, hno.1⟩
      have hvSa : v ∈ Sa := (mem_sdiffGenSubmonoid_iff ha_msg).mpr ⟨hvS, hno.2⟩
      have hueq : u = x := hx_msg.2.2 u huSa hu0 (leMonoid_iff.mpr ⟨v, hvSa, huv⟩)
      exact hu_ne hueq
    have ha_le : leMonoid S a x := by
      rcases h_one_a with hua | hva
      · exact leMonoid_iff.mpr ⟨v, hvS, hua ▸ huv⟩
      · exact leMonoid_iff.mpr ⟨u, huS, by rw [← hva, add_comm, huv]⟩
    obtain ⟨w, hwS, haw⟩ := leMonoid_iff.mp ha_le
    have hw0 : w ≠ 0 := fun h0 ↦ hxa (by simpa [h0] using haw.symm)
    have h_not_two_a : ∀ z ∈ S, 2 • a + z = x → False := by
      intro z hzS haz
      obtain ⟨e, he_mult, hle⟩ := (isSpecialStrong_iff.mp hSS) a haS ha0 a haS ha0
      obtain ⟨c, hcS, hce⟩ := leMonoid_iff.mp hle
      have he_m := mem_multSet_iff.mp he_mult
      have hx_eq : e + (c + z) = x := by
        calc
          e + (c + z) = (e + c) + z := by abel
          _ = (a + a) + z := by rw [hce]
          _ = 2 • a + z := by rw [two_nsmul]
          _ = x := haz
      have hcz_ne_a : c + z ≠ a := fun hcz ↦ by
        by_cases hz0 : z = 0
        · rw [hz0, add_zero] at hcz
          have hce_aa : e + a = a + a := hcz ▸ hce
          have hea : e = a := add_right_cancel hce_aa
          exact (mem_extraGensSet_iff.mp ha).2 (hea ▸ he_mult)
        · have hz_eq : z = a := ha_m.2.2 z hzS hz0
            (leMonoid_iff.mpr ⟨c, hcS, (add_comm z c).trans hcz⟩)
          have hcz' : c + a = a := hz_eq ▸ hcz
          have hc0 : c = 0 := add_right_cancel (b := a) (hcz'.trans (zero_add a).symm)
          have hce' : e = a + a := by simpa [hc0] using hce
          have he_min := he_m.2.2 a haS ha0
            (leMonoid_iff.mpr ⟨a, subset_intCone haS, hce'.symm⟩)
          exact ha0 (add_left_cancel (a := a)
            (by rw [← he_min] at hce'; exact hce'.trans (add_zero _).symm |>.symm))
      have heSa : e ∈ Sa := (mem_sdiffGenSubmonoid_iff ha_msg).mpr
        ⟨he_m.1, fun hea ↦ (mem_extraGensSet_iff.mp ha).2 (hea ▸ he_mult)⟩
      have hczSa : c + z ∈ Sa :=
        (mem_sdiffGenSubmonoid_iff ha_msg).mpr ⟨S.add_mem hcS hzS, hcz_ne_a⟩
      have hex_eq : e = x := hx_msg.2.2 e heSa he_m.2.1 (leMonoid_iff.mpr ⟨c + z, hczSa, hx_eq⟩)
      exact hx_not_mult (hex_eq ▸ he_mult)
    have hw_ne_a : w ≠ a := fun hwa ↦
      h_not_two_a 0 S.zero_mem (by rw [two_nsmul, add_zero, ← haw, hwa])
    have hw_msg : w ∈ msgSet S := by
      rw [mem_msgSet_iff]
      refine ⟨hwS, hw0, fun y hyS hy0 hyw ↦ ?_⟩
      by_contra hy_ne
      obtain ⟨z, hzS, hyz⟩ := leMonoid_iff.mp hyw
      have hz0 : z ≠ 0 := fun h0 ↦ hy_ne (by simpa [h0] using hyz)
      have hy_ne_a : y ≠ a := fun hya ↦ h_not_two_a z hzS (by
        calc
          2 • a + z = a + a + z := by rw [two_nsmul]
          _ = a + (y + z) := by rw [← hya, add_assoc]
          _ = a + w := by rw [hyz]
          _ = x := haw)
      have hz_ne_a : z ≠ a := fun hza ↦ h_not_two_a y hyS (by
        calc
          2 • a + y = a + a + y := by rw [two_nsmul]
          _ = a + (y + z) := by rw [← hza]; abel
          _ = a + w := by rw [hyz]
          _ = x := haw)
      have hay_ne_a : a + y ≠ a := fun h ↦
        hy0 (add_left_cancel (a := a) (h.trans (add_zero a).symm))
      have haySa : a + y ∈ Sa := (mem_sdiffGenSubmonoid_iff ha_msg).mpr
        ⟨S.add_mem haS hyS, hay_ne_a⟩
      have hzSa : z ∈ Sa := (mem_sdiffGenSubmonoid_iff ha_msg).mpr ⟨hzS, hz_ne_a⟩
      have hay0 : a + y ≠ 0 := fun h0 ↦ ha0 (funext fun i ↦
        (Nat.add_eq_zero_iff.mp (congrFun h0 i)).1)
      have hay_eq : a + y = x := hx_msg.2.2 (a + y) haySa hay0
        (leMonoid_iff.mpr ⟨z, hzSa, by rw [add_assoc, hyz, haw]⟩)
      exact hz0 (add_left_cancel (a := a + y) (by
        calc
          (a + y) + z = a + (y + z) := by abel
          _ = a + w := by rw [hyz]
          _ = x := haw
          _ = a + y := hay_eq.symm
          _ = (a + y) + 0 := (add_zero _).symm))
    by_cases hw_mult : w ∈ multSet S
    · exact ⟨w, hw_mult, haw⟩
    · have hwA : w ∈ extraGensSet S := mem_extraGensSet_iff.mpr ⟨hw_msg, hw_mult⟩
      obtain ⟨e, he_mult, hle⟩ := (isSpecialStrong_iff_forall_extraGens hS).mp hSS a ha w hwA
      obtain ⟨c, hcS, hce⟩ := leMonoid_iff.mp hle
      have he_m := mem_multSet_iff.mp he_mult
      have hce_x : e + c = x := hce.trans haw
      have hc_ne : c ≠ a := fun hca ↦ by
        have hew : e = w := add_right_cancel (b := a)
          (by calc e + a = e + c := by rw [hca]
            _ = a + w := hce
            _ = w + a := add_comm a w)
        exact hw_mult (hew ▸ he_mult)
      have heSa : e ∈ Sa := (mem_sdiffGenSubmonoid_iff ha_msg).mpr
        ⟨he_m.1, fun hea ↦ (mem_extraGensSet_iff.mp ha).2 (hea ▸ he_mult)⟩
      have hcSa : c ∈ Sa := (mem_sdiffGenSubmonoid_iff ha_msg).mpr ⟨hcS, hc_ne⟩
      have hex_eq : e = x := hx_msg.2.2 e heSa he_m.2.1 (leMonoid_iff.mpr ⟨c, hcSa, hce_x⟩)
      exact (hx_not_mult (hex_eq ▸ he_mult)).elim

/-- Lemma `\ref{SmenosXMED}`: if `S` is special strong and `a ∈ extraGensSet S`, then
`S \ {a}` is special strong iff whenever `a + e = a₁ + a₂` with `e ∈ E` and `a₁, a₂ ∈ A \ {a}`,
there exists `e' ∈ E \ {e}` with `a + e - e' ∈ S`. -/
theorem isSpecialStrong_sdiffGenSubmonoid_iff {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)}
    (hS : S.FG) (hSS : IsSpecialStrong S) {a : Fin p → ℕ} (ha : a ∈ extraGensSet S) :
    IsSpecialStrong (sdiffGenSubmonoid S (mem_extraGensSet_iff.mp ha).1) ↔
      ∀ e ∈ multSet S, ∀ a₁ ∈ extraGensSet S \ {a}, ∀ a₂ ∈ extraGensSet S \ {a},
        a + e = a₁ + a₂ → ∃ e' ∈ multSet S, e' ≠ e ∧ leMonoid S e' (a + e) := by
  let ha_msg := (mem_extraGensSet_iff.mp ha).1
  have ha_m := mem_msgSet_iff.mp ha_msg
  let Sa := sdiffGenSubmonoid S ha_msg
  have hSa_fg : Sa.FG := fg_sdiffGenSubmonoid hS ha_msg
  have hmult_eq : multSet Sa = multSet S := multSet_sdiffGenSubmonoid hS ha
  rw [isSpecialStrong_iff_forall_extraGens hSa_fg]
  constructor
  · intro hSa e _he a₁ ha₁ a₂ ha₂ heq
    have ha₁_msg : a₁ ∈ msgSet Sa := by
      rw [mem_msgSet_iff]
      have ha₁S := mem_msgSet_iff.mp (mem_extraGensSet_iff.mp ha₁.1).1
      exact ⟨(mem_sdiffGenSubmonoid_iff ha_msg).mpr ⟨ha₁S.1, ha₁.2⟩, ha₁S.2.1,
        fun y hy hy0 hyx ↦ ha₁S.2.2 y ((mem_sdiffGenSubmonoid_iff ha_msg).mp hy).1 hy0
          (leMonoid_mono (sdiffGenSubmonoid_le S ha_msg) hyx)⟩
    have ha₂_msg : a₂ ∈ msgSet Sa := by
      rw [mem_msgSet_iff]
      have ha₂S := mem_msgSet_iff.mp (mem_extraGensSet_iff.mp ha₂.1).1
      exact ⟨(mem_sdiffGenSubmonoid_iff ha_msg).mpr ⟨ha₂S.1, ha₂.2⟩, ha₂S.2.1,
        fun y hy hy0 hyx ↦ ha₂S.2.2 y ((mem_sdiffGenSubmonoid_iff ha_msg).mp hy).1 hy0
          (leMonoid_mono (sdiffGenSubmonoid_le S ha_msg) hyx)⟩
    have ha₁Sa : a₁ ∈ extraGensSet Sa := mem_extraGensSet_iff.mpr
      ⟨ha₁_msg, by rw [hmult_eq]; exact (mem_extraGensSet_iff.mp ha₁.1).2⟩
    have ha₂Sa : a₂ ∈ extraGensSet Sa := mem_extraGensSet_iff.mpr
      ⟨ha₂_msg, by rw [hmult_eq]; exact (mem_extraGensSet_iff.mp ha₂.1).2⟩
    obtain ⟨e', he'_mult, hle⟩ := hSa a₁ ha₁Sa a₂ ha₂Sa
    obtain ⟨c, hcSa, hce'⟩ := leMonoid_iff.mp hle
    rw [hmult_eq] at he'_mult
    rw [← heq] at hce'
    have hne : e' ≠ e := by
      rintro rfl
      have hca : c = a := add_left_cancel (a := e') (by rw [hce', add_comm])
      exact ((mem_sdiffGenSubmonoid_iff ha_msg).mp hcSa).2 hca
    exact ⟨e', he'_mult, hne,
      leMonoid_iff.mpr ⟨c, ((mem_sdiffGenSubmonoid_iff ha_msg).mp hcSa).1, hce'⟩⟩
  · intro hcond x₁ hx₁ x₂ hx₂
    rw [hmult_eq]
    have hsub := extraGensSet_sdiffGenSubmonoid_subset_of_isSpecialStrong hS hSS ha
    have haS : a ∈ S := ha_m.1
    rcases hsub hx₁ with hx₁A | ⟨e₁, he₁_mult, rfl⟩ <;>
      rcases hsub hx₂ with hx₂A | ⟨e₂, he₂_mult, rfl⟩
    · obtain ⟨e, he_mult, hle⟩ :=
        (isSpecialStrong_iff_forall_extraGens hS).mp hSS x₁ hx₁A.1 x₂ hx₂A.1
      obtain ⟨c, hcS, hce⟩ := leMonoid_iff.mp hle
      by_cases hca : c = a
      · subst hca
        obtain ⟨e', he'_mult, he'ne, hle'⟩ :=
          hcond e he_mult x₁ hx₁A x₂ hx₂A (by rw [← hce, add_comm])
        obtain ⟨u, huS, hue'⟩ := leMonoid_iff.mp hle'
        have hu_ne : u ≠ c := fun hua ↦ by
          subst hua
          exact he'ne (add_right_cancel (b := u) (hue'.trans (add_comm u e)))
        exact ⟨e', he'_mult, leMonoid_iff.mpr
          ⟨u, (mem_sdiffGenSubmonoid_iff ha_msg).mpr ⟨huS, hu_ne⟩, by rw [hue', ← hce, add_comm c]⟩⟩
      · exact ⟨e, he_mult, leMonoid_iff.mpr
          ⟨c, (mem_sdiffGenSubmonoid_iff ha_msg).mpr ⟨hcS, hca⟩, hce⟩⟩
    · refine ⟨e₂, he₂_mult, leMonoid_iff.mpr ⟨x₁ + a, ?_, by dsimp only; abel⟩⟩
      have hx₁_m := mem_msgSet_iff.mp (mem_extraGensSet_iff.mp hx₁).1
      have hx₁S : x₁ ∈ S := (mem_sdiffGenSubmonoid_iff ha_msg).mp hx₁_m.1 |>.1
      have ha_ne : x₁ + a ≠ a := fun h ↦ hx₁_m.2.1
        (add_right_cancel (b := a) (h.trans (zero_add a).symm))
      exact (mem_sdiffGenSubmonoid_iff ha_msg).mpr ⟨S.add_mem hx₁S haS, ha_ne⟩
    · refine ⟨e₁, he₁_mult, leMonoid_iff.mpr ⟨a + x₂, ?_, by dsimp only; abel⟩⟩
      have hx₂_m := mem_msgSet_iff.mp (mem_extraGensSet_iff.mp hx₂).1
      have hx₂S : x₂ ∈ S := (mem_sdiffGenSubmonoid_iff ha_msg).mp hx₂_m.1 |>.1
      have ha_ne : a + x₂ ≠ a := fun h ↦ hx₂_m.2.1
        (add_left_cancel (a := a) (h.trans (add_zero a).symm))
      exact (mem_sdiffGenSubmonoid_iff ha_msg).mpr ⟨S.add_mem haS hx₂S, ha_ne⟩
    · refine ⟨e₁, he₁_mult, leMonoid_iff.mpr ⟨2 • a + e₂, ?_, ?_⟩⟩
      · have h2a_ne : 2 • a + e₂ ≠ a := fun h ↦ by
          have h0 : a + (a + e₂) = a + 0 := by rw [← add_assoc, ← two_nsmul, h, add_zero]
          have h0' : a + e₂ = 0 := add_left_cancel h0
          exact ha_m.2.1 (funext fun i ↦ (Nat.add_eq_zero_iff.mp (congrFun h0' i)).1)
        exact (mem_sdiffGenSubmonoid_iff ha_msg).mpr
          ⟨S.add_mem (S.nsmul_mem haS 2) (multSet_subset S he₂_mult), h2a_ne⟩
      · dsimp only; rw [two_nsmul]; abel

/-- Lemma `\ref{MEDUnionFrob}` (`adjoinFrob` version): adjoining `fbVal m E S` to a special strong
`S ∈ ST E \ {R(E)}` produces a special strong semigroup in `ST E`. -/
theorem adjoinFrob_isSpecialStrong {p : ℕ} (m : MonomialOrder (Fin p)) {E : Set (Fin p → ℕ)}
    {S : AddSubmonoid (Fin p → ℕ)} (hS : S ∈ ST E) (hSS : IsSpecialStrong S)
    (hne : S ≠ bigSemigroup E) :
    adjoinFrob m E S ∈ ST E ∧ IsSpecialStrong (adjoinFrob m E S) :=
  ⟨adjoinFrob_mem_ST m hS hne, insert_frob_isSpecialStrong hS hSS hne (adjoinFrob m E S)
    (coe_adjoinFrob_of_mem_ST m hS hne) (multSet_adjoinFrob m hS hne)⟩

/-- Special-strong generator-removal condition (`Lemma \ref{SmenosXMED}`): for `S` special strong
and `a ∈ extraGensSet S`, `SatisfiesSpecialStrongRemovalConds S a` holds iff whenever
`a + e = a₁ + a₂` with `e ∈ multSet S` and `a₁, a₂ ∈ extraGensSet S \ {a}`, there exists
`e' ∈ multSet S \ {e}` with `a + e - e' ∈ S`. -/
def SatisfiesSpecialStrongRemovalConds {p : ℕ} (S : AddSubmonoid (Fin p → ℕ))
    (a : Fin p → ℕ) : Prop :=
  ∀ e ∈ multSet S, ∀ a₁ ∈ extraGensSet S \ {a}, ∀ a₂ ∈ extraGensSet S \ {a},
    a + e = a₁ + a₂ → ∃ e' ∈ multSet S, e' ≠ e ∧ leMonoid S e' (a + e)

theorem satisfiesSpecialStrongRemovalConds_def {p : ℕ} (S : AddSubmonoid (Fin p → ℕ))
    (a : Fin p → ℕ) :
    SatisfiesSpecialStrongRemovalConds S a =
      (∀ e ∈ multSet S, ∀ a₁ ∈ extraGensSet S \ {a}, ∀ a₂ ∈ extraGensSet S \ {a},
        a + e = a₁ + a₂ → ∃ e' ∈ multSet S, e' ≠ e ∧ leMonoid S e' (a + e)) := by
  rw [SatisfiesSpecialStrongRemovalConds]

lemma satisfiesSpecialStrongRemovalConds_iff {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)}
    {a : Fin p → ℕ} :
    SatisfiesSpecialStrongRemovalConds S a ↔
      ∀ e ∈ multSet S, ∀ a₁ ∈ extraGensSet S \ {a}, ∀ a₂ ∈ extraGensSet S \ {a},
        a + e = a₁ + a₂ → ∃ e' ∈ multSet S, e' ≠ e ∧ leMonoid S e' (a + e) := by
  rw [satisfiesSpecialStrongRemovalConds_def]

theorem sdiffGenSubmonoid_mem_ST_and_isSpecialStrong_iff {p : ℕ} {E : Set (Fin p → ℕ)}
    {S : AddSubmonoid (Fin p → ℕ)} (hS : S ∈ ST E) (hSS : IsSpecialStrong S)
    {a : Fin p → ℕ} (ha : a ∈ extraGensSet S) :
    let Sa := sdiffGenSubmonoid S (mem_extraGensSet_iff.mp ha).1
    (Sa ∈ ST E ∧ IsSpecialStrong Sa) ↔ SatisfiesSpecialStrongRemovalConds S a := by
  intro Sa
  have hS_st := mem_ST_iff.mp hS
  have hS_fg := (isCSemigroup_iff.mp hS_st.1).1
  have hSa_c := isCSemigroup_sdiffGenSubmonoid hS_st.1 (mem_extraGensSet_iff.mp ha).1
  have hSa_mult : multSet Sa = E := by
    rw [multSet_sdiffGenSubmonoid hS_fg ha, hS_st.2.2]
  have hiff : IsSpecialStrong Sa ↔ SatisfiesSpecialStrongRemovalConds S a :=
    isSpecialStrong_sdiffGenSubmonoid_iff hS_fg hSS ha
  constructor
  · intro h; exact hiff.mp h.2
  · intro h
    have hSS' := hiff.mpr h
    exact ⟨mem_ST_iff.mpr ⟨hSa_c, hSS'.isStrong, hSa_mult⟩, hSS'⟩

/-- Children of a special strong `S ∈ ST E` in the special-strong subtree of `G(E)` (lines 492–511),
replacing `(C1)–(C2)` by `SatisfiesSpecialStrongRemovalConds`. -/
noncomputable def specialStrongTreeChildren {p : ℕ} (m : MonomialOrder (Fin p))
    (E : Set (Fin p → ℕ)) (S : AddSubmonoid (Fin p → ℕ)) :
    Finset (AddSubmonoid (Fin p → ℕ)) := by
  classical
  exact if hS : S ∈ ST E ∧ IsSpecialStrong S then
    let hS_fg := (isCSemigroup_iff.mp (mem_ST_iff.mp hS.1).1).1
    ((extraGens S hS_fg).attach.filter fun a ↦
      SatisfiesSpecialStrongRemovalConds S a.1 ∧
        withBotMonoLT m (fbElem m E S) (a.1 : WithBot (Fin p → ℕ))).image fun a ↦
      sdiffGenSubmonoid S (mem_extraGensSet_iff.mp ((mem_extraGens_iff hS_fg).mp a.2)).1
  else ∅

theorem specialStrongTreeChildren_def {p : ℕ} (m : MonomialOrder (Fin p)) (E : Set (Fin p → ℕ))
    (S : AddSubmonoid (Fin p → ℕ)) :
    specialStrongTreeChildren m E S = (by
      classical
      exact if hS : S ∈ ST E ∧ IsSpecialStrong S then
        let hS_fg := (isCSemigroup_iff.mp (mem_ST_iff.mp hS.1).1).1
        ((extraGens S hS_fg).attach.filter fun a ↦
          SatisfiesSpecialStrongRemovalConds S a.1 ∧
            withBotMonoLT m (fbElem m E S) (a.1 : WithBot (Fin p → ℕ))).image fun a ↦
          sdiffGenSubmonoid S (mem_extraGensSet_iff.mp ((mem_extraGens_iff hS_fg).mp a.2)).1
      else ∅) := by rw [specialStrongTreeChildren]

lemma mem_specialStrongTreeChildren_iff {p : ℕ} {m : MonomialOrder (Fin p)} {E : Set (Fin p → ℕ)}
    {S T : AddSubmonoid (Fin p → ℕ)} :
    T ∈ specialStrongTreeChildren m E S ↔
      StrongTreeEdge m E S T ∧ IsSpecialStrong S ∧ IsSpecialStrong T := by
  classical
  rw [specialStrongTreeChildren_def]; constructor
  · intro hT; split_ifs at hT with hS
    · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and] at hT
      obtain ⟨⟨a, ha⟩, ⟨hcond, hlt⟩, rfl⟩ := hT
      have ha_ex : a ∈ extraGensSet S := (mem_extraGens_iff _).mp ha
      obtain ⟨hSa_ST, hSa_SS⟩ :=
        (sdiffGenSubmonoid_mem_ST_and_isSpecialStrong_iff hS.1 hS.2 ha_ex).mpr hcond
      exact ⟨(strongTreeEdge_iff_exists_sdiffGen m).mpr
        ⟨hS.1, hSa_ST, a, ha_ex, hlt, rfl⟩, hS.2, hSa_SS⟩
    · simp at hT
  · rintro ⟨hedge, hSS, hST⟩
    obtain ⟨hS, hT, a, ha, hlt, rfl⟩ := (strongTreeEdge_iff_exists_sdiffGen m).mp hedge
    rw [dite_eq_left ⟨hS, hSS⟩]
    have hS_fg := (isCSemigroup_iff.mp (mem_ST_iff.mp hS).1).1
    refine Finset.mem_image.mpr ⟨⟨a, (mem_extraGens_iff hS_fg).mpr ha⟩, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
      (sdiffGenSubmonoid_mem_ST_and_isSpecialStrong_iff hS hSS ha).mp ⟨hT, hST⟩, hlt⟩

/-- Level `d` of the special-strong BFS traversal starting at `R(E)`. -/
noncomputable def specialStrongTreeLevel {p : ℕ} (m : MonomialOrder (Fin p))
    (E : Set (Fin p → ℕ)) : ℕ → Finset (AddSubmonoid (Fin p → ℕ))
  | 0 => {bigSemigroup E}
  | d + 1 => by
    classical
    exact (specialStrongTreeLevel m E d).biUnion (specialStrongTreeChildren m E)

theorem specialStrongTreeLevel_zero {p : ℕ} (m : MonomialOrder (Fin p)) (E : Set (Fin p → ℕ)) :
    specialStrongTreeLevel m E 0 = {bigSemigroup E} := by
  rw [specialStrongTreeLevel]

theorem specialStrongTreeLevel_succ {p : ℕ} (m : MonomialOrder (Fin p)) (E : Set (Fin p → ℕ))
    (d : ℕ) :
    specialStrongTreeLevel m E (d + 1) = (by
      classical
      exact (specialStrongTreeLevel m E d).biUnion (specialStrongTreeChildren m E)) := by
  rw [specialStrongTreeLevel]

theorem mem_specialStrongTreeLevel_iff {p : ℕ} {m : MonomialOrder (Fin p)}
    {E : Set (Fin p → ℕ)} (hE : IsIncomparable E) (d : ℕ) (S : AddSubmonoid (Fin p → ℕ)) :
    S ∈ specialStrongTreeLevel m E d ↔
      S ∈ ST E ∧ IsSpecialStrong S ∧ genus S = genus (bigSemigroup E) + d := by
  classical
  induction d generalizing S with
  | zero =>
    rw [specialStrongTreeLevel_zero, Finset.mem_singleton, Nat.add_zero]
    refine ⟨?_, fun ⟨hS, _, hgen⟩ ↦ eq_bigSemigroup_of_mem_ST_of_genus_le hS (le_of_eq hgen)⟩
    rintro rfl
    exact ⟨bigSemigroup_mem_ST hE, bigSemigroup_isSpecialStrong hE, rfl⟩
  | succ k ih =>
    rw [specialStrongTreeLevel_succ, Finset.mem_biUnion]; constructor
    · rintro ⟨P, hP, hPS⟩
      rw [ih] at hP; rw [mem_specialStrongTreeChildren_iff] at hPS
      exact ⟨(strongTreeEdge_iff.mp hPS.1).2.1, hPS.2.2,
        by rw [genus_of_strongTreeEdge hPS.1, hP.2.2, Nat.add_assoc]⟩
    · rintro ⟨hS, hSS, hgen⟩
      have hne : S ≠ bigSemigroup E := fun h ↦ by rw [h] at hgen; omega
      obtain ⟨hP_ST, hP_SS⟩ := adjoinFrob_isSpecialStrong m hS hSS hne
      have hP_gen : genus (adjoinFrob m E S) + 1 = genus S := genus_adjoinFrob_add_one m hS hne
      refine ⟨adjoinFrob m E S, (ih _).mpr ⟨hP_ST, hP_SS, by omega⟩, ?_⟩
      rw [mem_specialStrongTreeChildren_iff, strongTreeEdge_iff]
      exact ⟨⟨hP_ST, hS, hne, rfl⟩, hP_SS, hSS⟩

/-- Special-strong variant of Algorithm `\ref{AlgoritmoStrongTree}` (lines 492–500): computes all
special strong `C(E)`-semigroups with genus at most `g`. -/
noncomputable def computeSpecialStrongTree {p : ℕ} (m : MonomialOrder (Fin p))
    (E : Set (Fin p → ℕ)) (g : ℕ) :
    Finset (AddSubmonoid (Fin p → ℕ)) := by
  classical
  exact if g < genus (bigSemigroup E) then ∅
  else (Finset.range (g - genus (bigSemigroup E) + 1)).biUnion (specialStrongTreeLevel m E)

theorem computeSpecialStrongTree_def {p : ℕ} (m : MonomialOrder (Fin p)) (E : Set (Fin p → ℕ))
    (g : ℕ) :
    computeSpecialStrongTree m E g = (by
      classical
      exact if g < genus (bigSemigroup E) then ∅
      else (Finset.range (g - genus (bigSemigroup E) + 1)).biUnion
        (specialStrongTreeLevel m E)) := by
  rw [computeSpecialStrongTree]

theorem mem_computeSpecialStrongTree_iff {p : ℕ} (m : MonomialOrder (Fin p))
    {E : Set (Fin p → ℕ)} (hE : IsIncomparable E) (g : ℕ) (S : AddSubmonoid (Fin p → ℕ)) :
    S ∈ computeSpecialStrongTree m E g ↔
      S ∈ ST E ∧ IsSpecialStrong S ∧ genus S ≤ g := by
  classical
  rw [computeSpecialStrongTree_def]; split_ifs with hlt
  · simp only [Finset.notMem_empty, false_iff, not_and]
    intro hS _ _; have := genus_bigSemigroup_le_of_mem_ST hS; omega
  · rw [Finset.mem_biUnion]; constructor
    · rintro ⟨d, hd, hSd⟩
      rw [Finset.mem_range] at hd; rw [mem_specialStrongTreeLevel_iff hE] at hSd
      exact ⟨hSd.1, hSd.2.1, by omega⟩
    · rintro ⟨hS, hSS, hgen⟩
      have hle := genus_bigSemigroup_le_of_mem_ST hS
      exact ⟨genus S - genus (bigSemigroup E), Finset.mem_range.mpr (by omega),
        (mem_specialStrongTreeLevel_iff hE _ S).mpr ⟨hS, hSS, by omega⟩⟩

end SpecialStrongTreeProps

end Papers.arxiv_2606_28420

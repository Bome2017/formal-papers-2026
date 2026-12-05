module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yaojun Chen, Yaokun Feng, Hui
   Lei, Jifu Lin, Zijian Ren, Xiaolin Wang, Ruilin Zheng, "An asymptotically tight bound on
   oriented diameter", arXiv:2610.09648, https://arxiv.org/abs/2610.09648v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09648.JoiningPaths
public import Papers.arxiv_2610_09648.RebuiltCore
import Mathlib.Tactic.Zify

/-!
# Step-1 Extraction Setup, Real Component `U`, and `ξ`-Tree Paths (`arXiv:2610.09648`)

Reduces a `CoreState G p` in the deficit range `δ + 9 ≤ r + t` (for both odd and even diameter)
to an `isOtherRedComp` component `U'` at eccentricity `ℓ + 1`, identifies the unique zero
attachment `ξ`, characterizes the real vertex set `U` and its real attachments in `G`, and
extracts the real `ξ`-tree paths of length `a(v) - (t + 2) ≤ ℓ` for Section 5 of
Ai–Chen–Feng–Lei–Lin–Ren–Wang–Zheng, *"An asymptotically tight bound on oriented diameter"*
(`arXiv:2610.09648`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_09648.ExtractionBranchInit`: unified Step-1 output at eccentricity `ℓ + 1`.
* `Papers.arxiv_2610_09648.exists_extractionBranchInit`: builds `ExtractionBranchInit` from any
  `CoreState G p` with `δ + 9 ≤ r + t`.
* `Papers.arxiv_2610_09648.ExtractionBranchInit.realU`, `xi`, `xi_dist`, `realU_connected`,
  `att_iff_mem_subUAtts`, `posAtt_mem_childEll_armTargets`, `xi_tree_path`: real-graph properties
  of `U` and `ξ`.

## Source correspondence

* `new.tex`, Section 5, Lemma 5.1 (`\label{lem:farthest-extraction}`,
  lines 442–457).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2610_09648

open Set
open scoped Graph Sym2 ArmedRootedGraph

section Step1Unified

/-- Unified Step-1 reduction data at eccentricity `ℓ + 1`, obtained from either odd or even
diameter when the saving `δ` lies in the deficit range `δ + 9 ≤ r + t`. -/
structure ExtractionBranchInit {V : Type*} (G : SimpleGraph V) (p : V) (δ : ℕ) where
  /-- Initial ambient rooted multigraph `J₀`. -/
  J₀ : ArmedRootedGraph V (Sym2 V)
  /-- Real vertex set of the initial outside component. -/
  C₀ : Set V
  hA₀ : IsAmbientAux G J₀ C₀
  /-- Descended rooted multigraph `J'` at eccentricity `ℓ + 1`. -/
  J' : ArmedRootedGraph V (Sym2 V)
  hC' : Case1Chain J₀ J'
  hconn' : (J'.graph.deleteVerts {J'.root}).Connected
  htwo' : ∃ v₁ ∈ rootNeighbors J', ∃ v₂ ∈ rootNeighbors J', v₁ ≠ v₂
  /-- External `isOtherRedComp` component `U'` of `J' - V(subA J')`. -/
  U' : Graph (V ⊕ ℕ) (Sym2 V ⊕ ℕ)
  hU' : U'.IsConnectedComponentOf (J'.graph.deleteVerts V(subA J'))
  ho_U' : isOtherRedComp J' U'
  /-- Real vertex `y` attaining the long return bound in `U'`. -/
  y : V
  hyU' : Sum.inl y ∈ V(U')
  hecc' : J'.graph.ecc J'.root = rebuiltBranchLen G.diam + 1
  hJℓ_ecc : (subUChild J' hconn' htwo' hU' false).graph.ecc
    (subUChild J' hconn' htwo' hU' false).root ≤ rebuiltBranchLen G.diam
  hJℓ_min : boundA (rebuiltBranchLen G.diam) - δ ≤
    candMinLen (subUChild J' hconn' htwo' hU' false)
      (rootedOrient true (subUChild J' hconn' htwo' hU' false))
      (rebuiltBranchLen G.diam) 0 (Sum.inl y)
  hdepth : ∀ v : V, Sum.inl v ∈ V(U') ∪ subUAtts J' U' →
    J'.graph.dist J'.root (Sum.inl v) = G.dist p v - (excessRad G.diam (radNat G) + 1) ∧
    excessRad G.diam (radNat G) + 2 ≤ G.dist p v

private lemma lt_boundA_of_deficit {r δ : ℕ} (hr5 : 5 ≤ r) (h2r : δ + 9 ≤ 2 * r) :
    δ < boundA r := by
  have hA : (boundA r : ℤ) = (r : ℤ) ^ 2 + r := by rw [coe_boundA]; ring
  have hsq : 3 * (r : ℤ) - 2 ≤ (r : ℤ) ^ 2 := by nlinarith
  omega

private lemma lt_boundF_sub_of_deficit {r δ w : ℕ} (hr5 : 5 ≤ r) (h2r : δ + 9 ≤ 2 * r)
    (hw : w ≤ r) : δ < boundF r - w := by
  have hF := coe_boundF r
  have hsq : 4 * (r : ℤ) - 8 ≤ (r : ℤ) ^ 2 := by nlinarith
  omega

private lemma lt_boundA_sub_of_deficit {r δ w : ℕ} (hr5 : 5 ≤ r) (h2r : δ + 9 ≤ 2 * r)
    (hw : w ≤ r) : δ < boundA r - w := by
  have hF := lt_boundF_sub_of_deficit hr5 h2r hw
  have hFA := boundF_le_boundA (by omega : 1 ≤ r)
  omega

/-- Constructs `ExtractionBranchInit` from any `CoreState G p` whose saving satisfies
`δ + 9 ≤ r + t`. -/
theorem exists_extractionBranchInit {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    {p : V} (hp : p ∈ G.center) (S : CoreState G p)
    (hδ_hi : coreSaving hG hbridge heven hp S + 9 ≤
      halfDiam G.diam + excessRad G.diam (radNat G)) :
    Nonempty (ExtractionBranchInit G p (coreSaving hG hbridge heven hp S)) := by
  have hmem := coreSaving_mem_coreSavingSet hG hbridge heven hp S
  revert hmem hδ_hi
  generalize coreSaving hG hbridge heven hp S = δ
  intro hδ_hi hmem
  set r := halfDiam G.diam
  set t := excessRad G.diam (radNat G)
  set ε := diamParity G.diam
  set ℓ := rebuiltBranchLen G.diam
  have hrad := radNat_eq hG
  have hd_eq := eq_two_mul_halfDiam_add_diamParity G.diam
  have hpar := diamParity_eq_zero_or_one G.diam
  have htr : t ≤ r := excessRad_le_halfDiam hG
  obtain ⟨_, hr5, h2r, _, _, hℓ3, _, _, hδ_2ℓ⟩ := deficit_range_params (ε := ε) htr hδ_hi
  have hℓ_val : ℓ = r + ε - 2 := rebuiltBranchLen_def G.diam
  rw [← hℓ_val] at hℓ3 hδ_2ℓ
  have hδ_lt_A := lt_boundA_of_deficit hr5 h2r
  have hR_lt : r < radNat G := by
    rcases hpar with h0 | h1
    · have := heven h0; omega
    · omega
  have hlam : G.diam ≤ radNat G + r := by omega
  have hrt : radNat G + r - G.diam = t := by omega
  rcases hpar with hε0 | hε1
  · have hℓ_eq : ℓ + 1 = r - 1 := by simp [ℓ, rebuiltBranchLen_def, hε0]; omega
    rw [coreSavingSet_even_eq hG hbridge heven hε0 hp S] at hmem
    rcases hmem with (hmem | ⟨s, _, hsY, hEq | ⟨_, hEq⟩⟩) |
        ⟨K, hK, hY, y, hyK, hd_cases⟩
    · simp only [Set.mem_singleton_iff] at hmem; exact (hδ_lt_A.ne hmem).elim
    · have hw := attWeight_le_on_partY hG hp hsY
      exact ((lt_boundA_sub_of_deficit hr5 h2r hw).ne hEq).elim
    · have hw := attWeight_le_on_partY hG hp hsY
      exact ((lt_boundF_sub_of_deficit hr5 h2r hw).ne hEq).elim
    · dsimp only at hd_cases
      have hbeta_eq : 2 * (radNat G + r - G.diam) - 9 =
          paramBeta (excessRad G.diam (radNat G)) := by
        rw [paramBeta_def]; omega
      have hr_eq : r = halfDiam G.diam := rfl
      let J := compAuxGraph hG hbridge S.hpq heven S.hcross hK
      have hA := compAuxGraph_isAmbientAux hG hbridge S.hpq heven S.hcross hK
      have hy_ord : Sum.inl y ∈ J.ordVerts := hA.ordVerts_eq ▸ Or.inl ⟨y, hyK, rfl⟩
      have hecc := compAuxGraph_ecc_le_of_partY hG hbridge hp S.hpq heven S.hcross hK hY
      have hstep := lem_independent_root_step hA hG (dist_le_diam_all hG)
        (exists_radNat_far_all hG) hecc hR_lt hlam hy_ord
      dsimp only at hstep
      have hlong :
          boundA r - δ ≤ (indepSelectedInput J r (2 * (radNat G + r - G.diam) - 9) hy_ord).length ∨
          (IsZeroReturn J (indepRootOrient J)
              (indepSelectedReturn J r (2 * (radNat G + r - G.diam) - 9) hy_ord) ∧
            boundA r - δ ≤
              (indepSelectedReturn J r (2 * (radNat G + r - G.diam) - 9) hy_ord).length) ∨
          ((∃ s, IsPosReturn J (indepRootOrient J)
              (indepSelectedReturn J r (2 * (radNat G + r - G.diam) - 9) hy_ord) s) ∧
            boundF r - δ ≤
              (indepSelectedReturn J r (2 * (radNat G + r - G.diam) - 9) hy_ord).length) := by
        have hstep1 := hstep.1.2.2.2.1
        have hstep2 := hstep.2.2.2.1
        have hqd := (candValid_def ..).mp hstep.2.1
        dsimp only [J] at hstep1 hstep2 hqd ⊢
        rw [← hbeta_eq, ← hr_eq] at hd_cases
        rcases hd_cases with hEq | ⟨hz, hEq⟩ | ⟨hpos, hEq⟩
        · left; omega
        · right; left; refine ⟨hz, by omega⟩
        · right; right; refine ⟨hpos, ?_⟩
          rcases hqd.2.2 with hz | ⟨_, _, _, _, hF⟩
          · obtain ⟨s, hs⟩ := hpos; exact (isZeroReturn_not_isPosReturn _ hz hs).elim
          · omega
      obtain ⟨JC, C', hsubC', hAC', heccC', hyJC', hdist', hminC'⟩ :=
        indepRootOrient_step1_to_C hA hG (dist_le_diam_all hG) (exists_radNat_far_all hG)
          hecc hR_lt hlam hr5 h2r hy_ord hlong
      have hR_eq : r - 1 = ℓ + 1 := hℓ_eq.symm
      rw [hR_eq] at heccC' hminC'
      have h2_ell1 : 2 ≤ ℓ + 1 := by omega
      have hδ_2ell1 : δ ≤ 2 * (ℓ + 1) - 3 := by omega
      obtain ⟨hF_lt, hAp_lt, h2R_lt, _, _, _⟩ :=
        extraction_step_bounds (s := ℓ + 1) (R := ℓ + 1) (δ := δ) h2_ell1 le_rfl hδ_2ell1
      have hbr_eq := extraction_branch_bounds hℓ3 hδ_2ℓ
      obtain ⟨J', hC', hconn', htwo', U', hU', hecc', hyJ', hyU', ho_U', hecc_ell, hmin_ell⟩ :=
        rootedOrient_otherRed_step false JC heccC' h2_ell1 hF_lt hAp_lt h2R_lt hyJC' hminC'
      rw [subU_ruleFor_false] at hecc_ell hmin_ell
      have hmin_ell' : boundA ℓ - δ ≤
          candMinLen (subUChild J' hconn' htwo' hU' false)
            (rootedOrient true (subUChild J' hconn' htwo' hU' false)) ℓ 0 (Sum.inl y) := by
        have h1 : ℓ + 1 - 1 = ℓ := by omega
        rw [h1] at hmin_ell
        have h2 : boundA (ℓ + 1) - δ - 2 * (ℓ + 1) = boundA ℓ - δ := hbr_eq.2.2
        omega
      have hecc_ell' : (subUChild J' hconn' htwo' hU' false).graph.ecc
          (subUChild J' hconn' htwo' hU' false).root ≤ ℓ := by
        have h1 : ℓ + 1 - 1 = ℓ := by omega
        rwa [h1] at hecc_ell
      refine ⟨⟨JC, C', hAC', J', hC', hconn', htwo', U', hU', ho_U', y, hyU', hecc',
        hecc_ell', hmin_ell', fun v hv ↦ ?_⟩⟩
      have hv_ord : Sum.inl v ∈ J'.ordVerts := mem_subU_subset_ordVerts J' hconn' htwo' hU' hv
      have hv_JC : Sum.inl v ∈ JC.ordVerts := hC'.ordVerts_sub hv_ord
      obtain ⟨hv_J, hdist_JC⟩ := hdist' (Sum.inl v) hv_JC
      have hv_in_K_or_att : v ∈ V(K) ∪ compPosAttachments G p S.q S.H K := by
        rw [hA.ordVerts_eq, compAuxGraph_armTargets] at hv_J
        rcases hv_J with ⟨x, hx, hxq⟩ | ⟨s, hs, hsq⟩
        · cases Sum.inl.inj hxq; exact Or.inl hx
        · cases Sum.inl.inj hsq; exact Or.inr hs
      have hvY : v ∈ partY G p S.q := by
        rcases hv_in_K_or_att with hvK | hvP
        · exact hY (Or.inl hvK)
        · exact hY (Or.inr (mem_compPosAttachments_iff.mp hvP).1)
      have hdist_J : J.graph.dist J.root (Sum.inl v) = G.dist p v - t := by
        rw [compAuxGraph_dist_ordVert hG hbridge S.hpq heven S.hcross hK hv_J,
          attWeight_of_mem_partY hvY, hε0, add_zero]
      have hdist_J' : J'.graph.dist J'.root (Sum.inl v) = JC.graph.dist JC.root (Sum.inl v) :=
        hC'.dist_eq (Sum.inl v) (J'.ordVerts_subset hv_ord)
      have hpos_v : 1 ≤ J'.graph.dist J'.root (Sum.inl v) :=
        (J'.connected.reachable J'.root_mem (J'.ordVerts_subset hv_ord)).pos_dist_of_ne
          (Ne.symm ((mem_ordVerts_iff J').mp hv_ord).2.1)
      dsimp only [J] at hdist_JC hdist_J
      refine ⟨?_, ?_⟩ <;> omega
  · have hℓ_eq : ℓ + 1 = r := by simp [ℓ, rebuiltBranchLen_def, hε1]; omega
    rw [coreSavingSet_odd_eq hG hbridge heven hε1 hp S] at hmem
    rcases hmem with hmem | ⟨K, hK, hY, y, hyK, _, hEq⟩
    · simp only [Set.mem_singleton_iff] at hmem; exact (hδ_lt_A.ne hmem).elim
    · let J := compAuxGraph hG hbridge S.hpq heven S.hcross hK
      have hA := compAuxGraph_isAmbientAux hG hbridge S.hpq heven S.hcross hK
      have hy_ord : Sum.inl y ∈ J.ordVerts := hA.ordVerts_eq ▸ Or.inl ⟨y, hyK, rfl⟩
      have hecc := compAuxGraph_ecc_le_of_partY hG hbridge hp S.hpq heven S.hcross hK hY
      have hspec := oddSelectedYReturn_spec hG hbridge heven hε1 hp S hK hY hyK
      have hgt : 2 * (radNat G + r - G.diam) - 7 = 2 * excessRad G.diam (radNat G) - 7 := by omega
      have hr_eq : r = halfDiam G.diam := rfl
      have hmin : boundA r - δ ≤
          candMinLen J (rootedOrient false J) r (2 * (radNat G + r - G.diam) - 7) (Sum.inl y) := by
        have h1 : (oddSelectedYReturn hG hbridge heven hε1 hp S hK hY hyK).length ≤ boundA r := by
          rw [hr_eq]; exact hspec.2.2.trans (Nat.sub_le _ _)
        dsimp only at hspec
        rw [hgt, hr_eq, ← hspec.2.1]; omega
      obtain ⟨J', hC', hconn', htwo', U', hU', hecc', hyJ', hyU', ho_U', hecc_ell, hmin_ell⟩ :=
        rootedOrient_otherRed_step_odd hA hG (dist_le_diam_all hG) (exists_radNat_far_all hG)
          hecc hR_lt hlam hr5 h2r hy_ord hmin
      have hbr_eq := extraction_branch_bounds hℓ3 hδ_2ℓ
      have hecc'' : J'.graph.ecc J'.root = ℓ + 1 := by rw [← hr_eq] at hecc'; omega
      have hℓ_half : ℓ + 1 = halfDiam G.diam := hℓ_eq
      have hmin_ell' : boundA ℓ - δ ≤
          candMinLen (subUChild J' hconn' htwo' hU' false)
            (rootedOrient true (subUChild J' hconn' htwo' hU' false)) ℓ 0 (Sum.inl y) := by
        have h1 : halfDiam G.diam - 1 = ℓ := by omega
        rw [h1] at hmin_ell
        have h2 : boundA (ℓ + 1) - δ - 2 * (ℓ + 1) = boundA ℓ - δ := hbr_eq.2.2
        rw [← hℓ_half] at hmin_ell; omega
      have hecc_ell' : (subUChild J' hconn' htwo' hU' false).graph.ecc
          (subUChild J' hconn' htwo' hU' false).root ≤ ℓ := by
        have h1 : halfDiam G.diam - 1 = ℓ := by omega
        rwa [h1] at hecc_ell
      refine ⟨⟨J, V(K), hA, J', hC', hconn', htwo', U', hU', ho_U', y, hyU', hecc'',
        hecc_ell', hmin_ell', fun v hv ↦ ?_⟩⟩
      have hv_ord : Sum.inl v ∈ J'.ordVerts := mem_subU_subset_ordVerts J' hconn' htwo' hU' hv
      have hv_J : Sum.inl v ∈ J.ordVerts := hC'.ordVerts_sub hv_ord
      have hv_in_K_or_att : v ∈ V(K) ∪ compPosAttachments G p S.q S.H K := by
        rw [hA.ordVerts_eq, compAuxGraph_armTargets] at hv_J
        rcases hv_J with ⟨x, hx, hxq⟩ | ⟨s, hs, hsq⟩
        · cases Sum.inl.inj hxq; exact Or.inl hx
        · cases Sum.inl.inj hsq; exact Or.inr hs
      have hvY : v ∈ partY G p S.q := by
        rcases hv_in_K_or_att with hvK | hvP
        · exact hY (Or.inl hvK)
        · exact hY (Or.inr (mem_compPosAttachments_iff.mp hvP).1)
      have hdist_J : J.graph.dist J.root (Sum.inl v) = G.dist p v - (t + 1) := by
        rw [compAuxGraph_dist_ordVert hG hbridge S.hpq heven S.hcross hK hv_J,
          attWeight_of_mem_partY hvY, hε1]
      have hdist_J' : J'.graph.dist J'.root (Sum.inl v) = J.graph.dist J.root (Sum.inl v) :=
        hC'.dist_eq (Sum.inl v) (J'.ordVerts_subset hv_ord)
      have hpos_v : 1 ≤ J'.graph.dist J'.root (Sum.inl v) :=
        (J'.connected.reachable J'.root_mem (J'.ordVerts_subset hv_ord)).pos_dist_of_ne
          (Ne.symm ((mem_ordVerts_iff J').mp hv_ord).2.1)
      refine ⟨?_, ?_⟩ <;> omega

end Step1Unified

section RealUAndXi

namespace ExtractionBranchInit

variable {V : Type*} {G : SimpleGraph V} {p : V} {δ : ℕ} (E : ExtractionBranchInit G p δ)

/-- The first auxiliary child `J_ℓ` formed from `U'` using `rule2 = false` (exact depths
`a(v) - t - 2`). -/
@[expose] noncomputable def childEll : ArmedRootedGraph V (Sym2 V) :=
  subUChild E.J' E.hconn' E.htwo' E.hU' false

/-- The real vertex set `U ⊆ V` corresponding to `V(E.U')`. -/
def realU : Set V := {x : V | Sum.inl x ∈ V(E.U')}

@[simp] lemma mem_realU_iff {x : V} : x ∈ E.realU ↔ Sum.inl x ∈ V(E.U') := Iff.rfl

lemma childEll_def : E.childEll = subUChild E.J' E.hconn' E.htwo' E.hU' false := rfl

lemma ordVert_eq_inl {z : V ⊕ ℕ} (hz : z ∈ E.J'.ordVerts) : ∃ v : V, z = Sum.inl v :=
  E.J₀.ordVerts_eq_inl (E.hC'.ordVerts_sub hz)

lemma mem_U_or_att_eq_inl {z : V ⊕ ℕ} (hz : z ∈ V(E.U') ∪ subUAtts E.J' E.U') :
    ∃ v : V, z = Sum.inl v :=
  E.ordVert_eq_inl (mem_subU_subset_ordVerts E.J' E.hconn' E.htwo' E.hU' hz)

lemma realU_nonempty : E.realU.Nonempty := ⟨E.y, E.hyU'⟩

lemma hy_childEll : Sum.inl E.y ∈ E.childEll.ordVerts :=
  (subUChild_ordVerts E.J' E.hconn' E.htwo' E.hU' false) ▸ Or.inl E.hyU'

lemma mem_realU_notMem_C₀_armTargets {u : V} (hu : u ∈ E.realU) : u ∈ E.C₀ := by
  have hu_ord : Sum.inl u ∈ E.J'.ordVerts :=
    mem_subU_subset_ordVerts E.J' E.hconn' E.htwo' E.hU' (Or.inl hu)
  have hu_J₀ : Sum.inl u ∈ E.J₀.ordVerts := E.hC'.ordVerts_sub hu_ord
  rw [E.hA₀.ordVerts_eq] at hu_J₀
  rcases hu_J₀ with ⟨x, hx, hxu⟩ | htar
  · exact (Sum.inl.inj hxu) ▸ hx
  · exfalso
    have htar' : Sum.inl u ∈ E.J'.armTargets :=
      E.hC'.mem_armTargets_of_mem _ htar (E.J'.ordVerts_subset hu_ord)
    exact notMem_subA_of_mem_subU E.hU' hu (armTargets_subset_subA E.J' htar')

/-- Real attachment equivalence: `s` is an attachment of `E.realU` in `G` iff `Sum.inl s` is an
attachment of `E.U'` in `E.J'`. -/
theorem att_iff_mem_subUAtts {s : V} :
    (s ∉ E.realU ∧ ∃ u ∈ E.realU, G.Adj u s) ↔ Sum.inl s ∈ subUAtts E.J' E.U' := by
  constructor
  · rintro ⟨hsU, u, huU, hadj⟩
    have huC₀ : u ∈ E.C₀ := E.mem_realU_notMem_C₀_armTargets huU
    have hex := E.hA₀.exit_complete u huC₀ s hadj
    by_cases hs_in : s ∈ E.C₀ ∨ Sum.inl s ∈ E.J₀.armTargets
    · have hl₀ : E.J₀.graph.IsLink (Sum.inl s(u, s)) (Sum.inl u) (Sum.inl s) := hex.1 hs_in
      have huV : Sum.inl u ∈ V(E.J'.graph) :=
        E.J'.ordVerts_subset (mem_subU_subset_ordVerts E.J' E.hconn' E.htwo' E.hU' (Or.inl huU))
      have hunr : Sum.inl u ≠ E.J₀.root := E.hC'.root_eq ▸
        ((mem_ordVerts_iff E.J').mp
          (mem_subU_subset_ordVerts E.J' E.hconn' E.htwo' E.hU' (Or.inl huU))).2.1
      have hs_ord₀ : Sum.inl s ∈ E.J₀.ordVerts := by
        rw [E.hA₀.ordVerts_eq]; rcases hs_in with hsC | hsT
        · exact Or.inl ⟨s, hsC, rfl⟩
        · exact Or.inr hsT
      have hsnr : Sum.inl s ≠ E.J₀.root := ((mem_ordVerts_iff E.J₀).mp hs_ord₀).2.1
      have hnr_sup : ∀ z ∈ hl₀.toWalk.support, z ≠ E.J₀.root := fun z hz ↦ by
        rw [Graph.IsLink.support_toWalk] at hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        exact hz.elim (· ▸ hunr) (· ▸ hsnr)
      obtain ⟨hv_sub, he_sub⟩ := E.hC'.lift_avoiding_root hl₀.toWalk huV hunr hnr_sup
      have hl' : E.J'.graph.IsLink (Sum.inl s(u, s)) (Sum.inl u) (Sum.inl s) :=
        (E.hC'.le.isLink_iff (he_sub _ (by simp))).mpr hl₀
      have hsA : Sum.inl s ∈ V(subA E.J') := by
        by_contra hsnotA
        have hlD : (E.J'.graph.deleteVerts V(subA E.J')).IsLink (Sum.inl s(u, s))
            (Sum.inl u) (Sum.inl s) := by
          rw [Graph.deleteVerts_isLink]
          exact ⟨hl', notMem_subA_of_mem_subU E.hU' huU, hsnotA⟩
        exact hsU ((E.hU'.le.isLink_iff
          (E.hU'.isClosedSubgraph.closed hlD.inc_left huU)).mpr hlD).right_mem
      exact (mem_subUAtts_iff).mpr ⟨hsA, Sum.inl u, huU, hl'.adj⟩
    · exfalso
      have hl₀ : E.J₀.graph.IsLink (Sum.inl s(u, s)) (Sum.inl u) E.J₀.root := hex.2 hs_in
      have hd1 : E.J₀.graph.dist E.J₀.root (Sum.inl u) = 1 := by
        have hle := Graph.Walk.dist_le hl₀.symm.toWalk E.J₀.root_mem
        have hpos : 1 ≤ E.J₀.graph.dist E.J₀.root (Sum.inl u) :=
          (E.J₀.connected.reachable E.J₀.root_mem hl₀.left_mem).pos_dist_of_ne
            fun h ↦ E.hA₀.root_notMem_inl ⟨u, huC₀, h.symm⟩
        rw [Graph.IsLink.length_toWalk] at hle; omega
      have huV : Sum.inl u ∈ V(E.J'.graph) :=
        E.J'.ordVerts_subset (mem_subU_subset_ordVerts E.J' E.hconn' E.htwo' E.hU' (Or.inl huU))
      have hd1' : E.J'.graph.dist E.J'.root (Sum.inl u) = 1 :=
        (E.hC'.dist_eq (Sum.inl u) huV).trans hd1
      exact notMem_subA_of_mem_subU E.hU' huU
        (rootNeighbors_subset_subA E.J' E.hconn' E.htwo'
          (mem_rootNeighbors_of_dist_eq_one E.J' hd1'))
  · intro hsA
    rw [mem_subUAtts_iff] at hsA
    rcases hsA with ⟨hs_subA, u', huU', hadj'⟩
    obtain ⟨u, rfl⟩ := E.ordVert_eq_inl
      (mem_subU_subset_ordVerts E.J' E.hconn' E.htwo' E.hU' (Or.inl huU'))
    refine ⟨fun hsU ↦ notMem_subA_of_mem_subU E.hU' hsU hs_subA, u, huU', ?_⟩
    obtain ⟨e, hl'⟩ := hadj'
    have hu_ord : Sum.inl u ∈ E.J₀.ordVerts := E.hC'.ordVerts_sub
      (mem_subU_subset_ordVerts E.J' E.hconn' E.htwo' E.hU' (Or.inl huU'))
    have hs_ord : Sum.inl s ∈ E.J₀.ordVerts := E.hC'.ordVerts_sub
      (mem_subU_subset_ordVerts E.J' E.hconn' E.htwo' E.hU' (Or.inr ((mem_subUAtts_iff).mpr
        ⟨hs_subA, Sum.inl u, huU', ⟨e, hl'⟩⟩)))
    have he_ord := E.J₀.ordEdges_of_isLink_ordVerts (hl'.mono E.hC'.le) hu_ord hs_ord
    obtain ⟨e₀, rfl⟩ := E.J₀.ordEdges_eq_inl he_ord
    exact (E.hA₀.link_inl_adj (hl'.mono E.hC'.le) hu_ord hs_ord).1

/-- `E.realU` induces a connected subgraph of `G`. -/
theorem realU_connected : (G.induce E.realU).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨E.y, E.hyU'⟩, fun ⟨x, hxU⟩ ↦ ?_⟩
  obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp (E.hU'.connected.reachable E.hyU' hxU)
  let wJ₀ : E.J₀.graph.Walk (Sum.inl E.y) (Sum.inl x) :=
    (w.mapLe (E.hU'.le.trans Graph.deleteVerts_le)).mapLe E.hC'.le
  have hw_ord : ∀ z ∈ wJ₀.support, z ∈ E.J₀.ordVerts := fun z hz ↦ by
    rw [Graph.Walk.support_mapLe_eq_support, Graph.Walk.support_mapLe_eq_support] at hz
    exact E.hC'.ordVerts_sub (mem_subU_subset_ordVerts E.J' E.hconn' E.htwo' E.hU'
      (Or.inl (w.support_subset_vertexSet E.hyU' z hz)))
  let rG : G.Walk E.y x := (E.hA₀.toRealWalk wJ₀ hw_ord).toSimpleGraph
  have hrG_sup : ∀ z ∈ rG.support, z ∈ E.realU := fun z hz ↦ by
    rw [mem_realU_iff]
    have hz' : Sum.inl z ∈ (E.hA₀.toRealWalk wJ₀ hw_ord).support.map (Sum.inl : V → V ⊕ ℕ) :=
      List.mem_map_of_mem (f := Sum.inl) (by rwa [Graph.Walk.support_toSimpleGraph] at hz)
    rw [E.hA₀.toRealWalk_support wJ₀ hw_ord, Graph.Walk.support_mapLe_eq_support,
      Graph.Walk.support_mapLe_eq_support] at hz'
    exact w.support_subset_vertexSet E.hyU' (Sum.inl z) hz'
  exact ⟨rG.induce E.realU hrG_sup⟩

lemma childEll_ecc_eq (hℓ3 : 3 ≤ rebuiltBranchLen G.diam)
    (hδ_2ℓ : δ ≤ 2 * rebuiltBranchLen G.diam - 5) :
    E.childEll.graph.ecc E.childEll.root = rebuiltBranchLen G.diam := by
  have hecc_le : E.childEll.graph.ecc E.childEll.root ≤ rebuiltBranchLen G.diam := by
    simpa only [← E.childEll_def] using E.hJℓ_ecc
  have hmin : boundA (rebuiltBranchLen G.diam) - δ ≤
      candMinLen E.childEll (rootedOrient true E.childEll)
        (rebuiltBranchLen G.diam) 0 (Sum.inl E.y) := by
    simpa only [← E.childEll_def] using E.hJℓ_min
  set ℓ := rebuiltBranchLen G.diam
  have hbr := (extraction_branch_bounds hℓ3 hδ_2ℓ).2.1
  by_contra hne
  have hlt : E.childEll.graph.ecc E.childEll.root ≤ ℓ - 1 := by omega
  obtain ⟨-, ⟨q, hq, hq_C, -⟩⟩ := rootedOrient_spec true E.childEll le_rfl E.hy_childEll
  have hz := E.childEll.connected.dist_le_ecc E.childEll.root_mem
    (E.childEll.ordVerts_subset E.hy_childEll)
  have hqA := (hq_C.trans (boundC_le_boundA hz)).trans (boundA_mono hlt)
  have hq' := candValid_mono (hecc_le.trans (le_refl ℓ)) (Nat.zero_le 0) hq
  have hle := candMinLen_le hq'
  omega

lemma not_hasPosGeodesic_y (hℓ3 : 3 ≤ rebuiltBranchLen G.diam)
    (hδ_2ℓ : δ ≤ 2 * rebuiltBranchLen G.diam - 5) :
    ¬ HasPosGeodesic E.childEll (Sum.inl E.y) := by
  intro hpos
  have hecc_le : E.childEll.graph.ecc E.childEll.root ≤ rebuiltBranchLen G.diam := by
    simpa only [← E.childEll_def] using E.hJℓ_ecc
  have hmin : boundA (rebuiltBranchLen G.diam) - δ ≤
      candMinLen E.childEll (rootedOrient true E.childEll)
        (rebuiltBranchLen G.diam) 0 (Sum.inl E.y) := by
    simpa only [← E.childEll_def] using E.hJℓ_min
  set ℓ := rebuiltBranchLen G.diam
  have hbr := (extraction_branch_bounds hℓ3 hδ_2ℓ).1
  obtain ⟨-, ⟨q, hq, -, hq_I⟩⟩ := rootedOrient_spec true E.childEll hecc_le E.hy_childEll
  have hz_pos : 1 ≤ E.childEll.graph.dist E.childEll.root (Sum.inl E.y) :=
    ord_pos_dist_step E.hy_childEll
  have hzR : E.childEll.graph.dist E.childEll.root (Sum.inl E.y) ≤ ℓ :=
    (E.childEll.connected.dist_le_ecc E.childEll.root_mem
      (E.childEll.ordVerts_subset E.hy_childEll)).trans hecc_le
  have hqF := (hq_I hpos).trans (boundI_le_boundF hz_pos hzR)
  have hle := candMinLen_le hq
  omega

private lemma walk_cons_of_length_pos {γ ε : Type*} {H : Graph γ ε} {a b : γ}
    (w : H.Walk a b) (hw : 0 < w.length) :
    ∃ (z₁ : γ) (e : ε) (hl : H.IsLink e a z₁) (q : H.Walk z₁ b), w = .cons e hl q := by
  match w with
  | .nil => simp at hw
  | .cons e hl q => exact ⟨_, e, hl, q, rfl⟩

/-- The unique zero attachment `ξ ∈ V` of `E.U'` in `E.J'`, equal to the branch root of
`E.U' ∪ subUAtts E.J' E.U'`. -/
noncomputable def xi (hℓ3 : 3 ≤ rebuiltBranchLen G.diam)
    (hδ_2ℓ : δ ≤ 2 * rebuiltBranchLen G.diam - 5) : V :=
  have hv₀ := (isOtherRedComp_def E.J' E.U').mp E.ho_U'
  have hz : hv₀.choose ∈ subUAtts E.J' E.U' := by
    classical
    have hnpos := E.not_hasPosGeodesic_y hℓ3 hδ_2ℓ
    have hyV := E.childEll.ordVerts_subset E.hy_childEll
    have htw := rootedTreeWalk_of_not_hasPosGeodesic E.childEll E.hy_childEll hnpos
    have hne_y : Sum.inl E.y ≠ E.childEll.root :=
      ((mem_ordVerts_iff E.childEll).mp E.hy_childEll).2.1
    have hlen : 0 < (rootedTreeWalk E.childEll (Sum.inl E.y) hyV).length := by
      rw [rootedTreeWalk_length]
      exact (E.childEll.connected.reachable E.childEll.root_mem hyV).pos_dist_of_ne hne_y.symm
    obtain ⟨z₁, e, hl, q, hw⟩ := walk_cons_of_length_pos _ hlen
    have he_ord : e ∈ E.childEll.ordEdges := htw.2 e (by rw [hw]; simp)
    obtain ⟨e₀, rfl⟩ := E.childEll.ordEdges_eq_inl he_ord
    have hz₁_ord : z₁ ∈ E.childEll.ordVerts := by
      have hmem := htw.1 z₁ (by rw [hw]; simp [q.start_mem_support])
      rcases hmem with hzr | hzo
      · exact (hl.ne hzr.symm).elim
      · exact hzo.1.1
    have hl' : E.childEll.graph.IsLink (Sum.inl e₀) z₁ (subURoot E.J') := by
      rw [← subUChild_root E.J' E.hconn' E.htwo' E.hU' false]; exact hl.symm
    obtain ⟨s, hs0, -⟩ :=
      subUChild_zero_root_link E.J' E.hconn' E.htwo' E.hU' false hz₁_ord hl'
    have hs_eq : s = hv₀.choose :=
      mem_singleton_iff.mp (subUZeroAtts_redOther_subset E.J' hv₀.choose_spec.2 hs0)
    exact hs_eq ▸ subUZeroAtts_mem_att hs0
  (E.mem_U_or_att_eq_inl (Or.inr hz)).choose

lemma xi_spec (hℓ3 : 3 ≤ rebuiltBranchLen G.diam)
    (hδ_2ℓ : δ ≤ 2 * rebuiltBranchLen G.diam - 5) :
    let ξ := E.xi hℓ3 hδ_2ℓ
    Sum.inl ξ ∈ subUZeroAtts E.J' E.U' ∧
    subUZeroAtts E.J' E.U' = {Sum.inl ξ} ∧
    isOtherRedLabel E.J' (Sum.inl ξ) ∧
    (∀ x ∈ V(E.U') ∪ subUAtts E.J' E.U', branchRoot E.J' x = Sum.inl ξ) ∧
    ξ ∉ E.realU ∧ (∃ u ∈ E.realU, G.Adj u ξ) := by
  classical
  have hv₀ := (isOtherRedComp_def E.J' E.U').mp E.ho_U'
  have hnpos := E.not_hasPosGeodesic_y hℓ3 hδ_2ℓ
  have hyV := E.childEll.ordVerts_subset E.hy_childEll
  have htw := rootedTreeWalk_of_not_hasPosGeodesic E.childEll E.hy_childEll hnpos
  have hne_y : Sum.inl E.y ≠ E.childEll.root :=
    ((mem_ordVerts_iff E.childEll).mp E.hy_childEll).2.1
  have hlen : 0 < (rootedTreeWalk E.childEll (Sum.inl E.y) hyV).length := by
    rw [rootedTreeWalk_length]
    exact (E.childEll.connected.reachable E.childEll.root_mem hyV).pos_dist_of_ne hne_y.symm
  have hz0 : hv₀.choose ∈ subUZeroAtts E.J' E.U' := by
    obtain ⟨z₁, e, hl, q, hw⟩ := walk_cons_of_length_pos _ hlen
    have he_ord : e ∈ E.childEll.ordEdges := htw.2 e (by rw [hw]; simp)
    obtain ⟨e₀, rfl⟩ := E.childEll.ordEdges_eq_inl he_ord
    have hz₁_ord : z₁ ∈ E.childEll.ordVerts := by
      have hmem := htw.1 z₁ (by rw [hw]; simp [q.start_mem_support])
      rcases hmem with hzr | hzo
      · exact (hl.ne hzr.symm).elim
      · exact hzo.1.1
    have hl' : E.childEll.graph.IsLink (Sum.inl e₀) z₁ (subURoot E.J') := by
      rw [← subUChild_root E.J' E.hconn' E.htwo' E.hU' false]; exact hl.symm
    obtain ⟨s, hs0, -⟩ :=
      subUChild_zero_root_link E.J' E.hconn' E.htwo' E.hU' false hz₁_ord hl'
    have hs_eq : s = hv₀.choose :=
      mem_singleton_iff.mp (subUZeroAtts_redOther_subset E.J' hv₀.choose_spec.2 hs0)
    exact hs_eq ▸ hs0
  have hxi_eq : Sum.inl (E.xi hℓ3 hδ_2ℓ) = hv₀.choose := by
    unfold ExtractionBranchInit.xi
    exact (E.mem_U_or_att_eq_inl (Or.inr (subUZeroAtts_mem_att hz0))).choose_spec.symm
  have hsub : subUZeroAtts E.J' E.U' ⊆ {Sum.inl (E.xi hℓ3 hδ_2ℓ)} := by
    rw [hxi_eq]; exact subUZeroAtts_redOther_subset E.J' hv₀.choose_spec.2
  have hmem0 : Sum.inl (E.xi hℓ3 hδ_2ℓ) ∈ subUZeroAtts E.J' E.U' := hxi_eq ▸ hz0
  have heq_set : subUZeroAtts E.J' E.U' = {Sum.inl (E.xi hℓ3 hδ_2ℓ)} :=
    Subset.antisymm hsub (singleton_subset_iff.mpr hmem0)
  have hatt := E.att_iff_mem_subUAtts.mpr (subUZeroAtts_mem_att hmem0)
  refine ⟨hmem0, heq_set, hxi_eq ▸ hv₀.choose_spec.1, fun x hx ↦ ?_, hatt.1, hatt.2⟩
  rw [hxi_eq]; exact hv₀.choose_spec.2 x hx

lemma xi_dist (hℓ3 : 3 ≤ rebuiltBranchLen G.diam)
    (hδ_2ℓ : δ ≤ 2 * rebuiltBranchLen G.diam - 5) :
    G.dist p (E.xi hℓ3 hδ_2ℓ) = rebuiltPrefixLen G.diam (radNat G) := by
  have hspec := E.xi_spec hℓ3 hδ_2ℓ
  have h1 := subUZeroAtts_dist hspec.1
  have hd := E.hdepth (E.xi hℓ3 hδ_2ℓ) (Or.inr (subUZeroAtts_mem_att hspec.1))
  rw [rebuiltPrefixLen_def]; omega

lemma posAtt_mem_childEll_armTargets (hℓ3 : 3 ≤ rebuiltBranchLen G.diam)
    (hδ_2ℓ : δ ≤ 2 * rebuiltBranchLen G.diam - 5) {s : V}
    (hs_not : s ∉ E.realU) (hs_adj : ∃ u ∈ E.realU, G.Adj u s)
    (hne : s ≠ E.xi hℓ3 hδ_2ℓ) :
    Sum.inl s ∈ E.childEll.armTargets := by
  have hspec := E.xi_spec hℓ3 hδ_2ℓ
  have hsA : Sum.inl s ∈ subUAtts E.J' E.U' := E.att_iff_mem_subUAtts.mp ⟨hs_not, hs_adj⟩
  have hs_ord := mem_subU_subset_ordVerts E.J' E.hconn' E.htwo' E.hU' (Or.inr hsA)
  have hs_pos : 1 ≤ E.J'.graph.dist E.J'.root (Sum.inl s) := ord_pos_dist_step hs_ord
  have hs_ne1 : E.J'.graph.dist E.J'.root (Sum.inl s) ≠ 1 := fun h1 ↦ by
    have hm : Sum.inl s ∈ subUZeroAtts E.J' E.U' := mem_subUZeroAtts_iff.mpr ⟨hsA, h1⟩
    rw [hspec.2.1, mem_singleton_iff] at hm
    exact hne (Sum.inl.inj hm)
  rw [childEll_def, subUChild_armTargets, mem_subUPosAtts_iff]
  exact ⟨hsA, by omega⟩

/-- For every vertex `v ∈ U ∪ att(U)`, the branch tree of `E.J'` gives a real `ξ`–`v` path of
length `a(v) - (t + 2) ≤ ℓ`. -/
theorem xi_tree_path [Finite V] (hG : G.Connected) (hp : p ∈ G.center)
    (hℓ3 : 3 ≤ rebuiltBranchLen G.diam) (hδ_2ℓ : δ ≤ 2 * rebuiltBranchLen G.diam - 5)
    {v : V} (hv : v ∈ E.realU ∨ (v ∉ E.realU ∧ ∃ u ∈ E.realU, G.Adj u v)) :
    ∃ R_ξv : G.Walk (E.xi hℓ3 hδ_2ℓ) v,
      R_ξv.IsPath ∧
      rebuiltPrefixLen G.diam (radNat G) + R_ξv.length = G.dist p v ∧
      R_ξv.length ≤ rebuiltBranchLen G.diam := by
  let ξ := E.xi hℓ3 hδ_2ℓ
  have hspec := E.xi_spec hℓ3 hδ_2ℓ
  have hξ_dist := E.xi_dist hℓ3 hδ_2ℓ
  have hsum := rebuiltPrefixLen_add_rebuiltBranchLen hG hp hξ_dist
  have hv_mem : Sum.inl v ∈ V(E.U') ∪ subUAtts E.J' E.U' := by
    rcases hv with hvU | hvA
    · exact Or.inl hvU
    · exact Or.inr (E.att_iff_mem_subUAtts.mp hvA)
  have hv_ord : Sum.inl v ∈ E.J'.ordVerts :=
    mem_subU_subset_ordVerts E.J' E.hconn' E.htwo' E.hU' hv_mem
  have hvV := E.J'.ordVerts_subset hv_ord
  have hbr_v : branchRoot E.J' (Sum.inl v) = Sum.inl ξ := hspec.2.2.2.1 (Sum.inl v) hv_mem
  have hnpos : ¬ HasPosGeodesic E.J' (Sum.inl v) := fun hp_geo ↦
    main_not_otherRed_step E.J'
      ((isRedLabel_iff_of_ordVert_hasPosGeodesic E.J' hv_ord).mpr hp_geo) (hbr_v ▸ hspec.2.2.1)
  have htw := rootedTreeWalk_of_not_hasPosGeodesic E.J' hv_ord hnpos
  have hne_v : Sum.inl v ≠ E.J'.root := ((mem_ordVerts_iff E.J').mp hv_ord).2.1
  have htw_len : (rootedTreeWalk E.J' (Sum.inl v) hvV).length =
      E.J'.graph.dist E.J'.root (Sum.inl v) := rootedTreeWalk_length E.J' hvV
  have hpos_len : 0 < (rootedTreeWalk E.J' (Sum.inl v) hvV).length := by
    rw [htw_len]; exact ord_pos_dist_step hv_ord
  obtain ⟨z₁, e, hl, q, hrtw⟩ := walk_cons_of_length_pos _ hpos_len
  have hz₁_eq : z₁ = Sum.inl ξ := by
    have h1 := branchRoot_apply E.J' hvV hne_v
    rw [hrtw, walkGetVert_cons_succ, walkGetVert_zero] at h1
    exact h1.symm.trans hbr_v
  have hq_p : q.IsPath := by
    have hp' := hrtw ▸ rootedTreeWalk_isPath E.J' hvV
    exact ((Graph.Walk.isPath_cons e hl q).mp hp').1
  have hq_ord : ∀ z ∈ q.support, z ∈ E.J'.ordVerts := fun z hz ↦ by
    have hmem := htw.1 z (by rw [hrtw, Graph.Walk.support_cons, List.mem_cons]; exact Or.inr hz)
    have hnr : z ≠ E.J'.root := fun hzr ↦ by
      have hp' := hrtw ▸ rootedTreeWalk_isPath E.J' hvV
      exact ((Graph.Walk.isPath_cons e hl q).mp hp').2 (hzr ▸ hz)
    rcases hmem with h0 | h0
    · exact (hnr h0).elim
    · exact h0.1.1
  let q' : E.J'.graph.Walk (Sum.inl ξ) (Sum.inl v) := q.copy hz₁_eq rfl
  have hq'_ord : ∀ z ∈ (q'.mapLe E.hC'.le).support, z ∈ E.J₀.ordVerts := fun z hz ↦ by
    rw [Graph.Walk.support_mapLe_eq_support, Graph.Walk.support_copy] at hz
    exact E.hC'.ordVerts_sub (hq_ord z hz)
  let rG : G.Walk ξ v := (E.hA₀.toRealWalk (q'.mapLe E.hC'.le) hq'_ord).toSimpleGraph
  have hrG_p : rG.IsPath := by
    rw [Graph.Walk.isPath_toSimpleGraph_iff]
    apply E.hA₀.toRealWalk_isPath
    rw [Graph.Walk.isPath_mapLe, Graph.Walk.isPath_copy]
    exact hq_p
  have hrG_len : rG.length + 1 = E.J'.graph.dist E.J'.root (Sum.inl v) := by
    have hlen_q : q.length + 1 = (rootedTreeWalk E.J' (Sum.inl v) hvV).length := by
      rw [hrtw, Graph.Walk.length_cons]
    have hrG_eq : rG.length = q.length := by
      simp [rG, Graph.Walk.length_toSimpleGraph, q']
    omega
  obtain ⟨hd_eq, hd_ge⟩ := E.hdepth v hv_mem
  have hle_rad : G.dist p v ≤ radNat G := dist_le_radNat_of_mem_center hG hp v
  rw [rebuiltPrefixLen_def] at hsum ⊢
  exact ⟨rG, hrG_p, by omega, by omega⟩

end ExtractionBranchInit

end RealUAndXi

end Papers.arxiv_2610_09648

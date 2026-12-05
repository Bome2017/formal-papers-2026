module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Taghavi, "Zero-divisor graphs and
   zero-divisor real rank of $C^*$-algebras", arXiv:2610.15160,
   https://arxiv.org/abs/2610.15160. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Dimension.CubePartition
public import PaperLib.Topology.Dimension.EuclideanDimension
public import PaperLib.Topology.Order.DedekindCompletion
public import PaperLib.Topology.Order.LinearContinuum
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2610_15160.AlmostPAndRealRank

import Mathlib.Order.PiLex
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UrysohnsLemma
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Levy's Compact Almost-$P$-Space, Finite Powers, and $C(X \times [0, 1])$

This module formalizes Sections 3.1--3.2 of Ali Taghavi, *"Zero-divisor graphs and zero-divisor
real rank of $C^*$-algebras"* (`arXiv:2610.15160`, `Positive_Graph-ZDRR.tex`, lines 929--1120):

1. **Levy's compact connected totally ordered almost-$P$-space `LevySpace`**
   (`Positive_Graph-ZDRR.tex`, lines 929--943, citing Levy 1977, Proposition 2.3):
   explicit construction from Hausdorff's $\eta_1$-ordered set over $\omega_1$ and a compact
   closed interval in its Dedekind completion, yielding a nontrivial compact connected Hausdorff
   linear continuum that is an almost-$P$-space.
2. **Covering dimension of finite powers of compact connected linear continua**
   (`Positive_Graph-ZDRR.tex`, lines 967--991):
   - `hasCoveringDimLE_pi_fin_of_compact_connected`,
     `not_hasCoveringDimLT_pi_fin_of_compact_connected`,
     `coveringDim_pi_fin_eq`:
     for every compact connected nontrivial linearly ordered topological space $L$ and every
     $n \in \mathbb{N}$, $\dim(L^n) = n$.
3. **Theorem 3.2 and Remark 3.1** (`Positive_Graph-ZDRR.tex`, lines 1017--1040):
   - `coveringDim_levySpace_pow`, `realRank_continuousMap_levySpace_pow`,
     `zeroDivisorRealRank_continuousMap_levySpace_pow`,
     `exists_commCStarAlgebra_zeroDivisorRealRank_eq`:
     for every $n \in \mathbb{N}$, $ZDRR(C(X^n)) = RR(C(X^n)) = \dim(X^n) = n$ for
     $X = \mathrm{LevySpace}$.
4. **Theorem 3.3** (`Positive_Graph-ZDRR.tex`, lines 1044--1081):
   - `hasZeroDivisorRealRankLE_zero_continuousMap_prod_unitInterval`,
     `zeroDivisorRealRank_continuousMap_prod_unitInterval_eq_zero`:
     for every compact Hausdorff space $X$, $ZDRR(C(X \times [0, 1])) = 0$.
5. **Corollary 3.1** (`Positive_Graph-ZDRR.tex`, lines 1083--1100):
   - `zeroDivisorRealRank_and_realRank_levySpace_pow_prod_unitInterval`,
     `exists_compact_t2_zeroDivisorRealRank_eq_zero_and_le_realRank`:
     for every $n \in \mathbb{N}$, $Y_n = X^n \times [0, 1]$ satisfies $ZDRR(C(Y_n)) = 0$ and
     $RR(C(Y_n)) \ge n$.
-/

public section

namespace Papers.arxiv_2610_15160

open Filter Function Metric Set Topology
open scoped CStarAlgebra DedekindCutTopology ENNReal NNReal unitInterval

/-! ### Section 1: Levy's Compact Connected Totally Ordered Almost-$P$-Space -/

section LevyConstruction

private abbrev Omega1 : Type := (Cardinal.aleph.{0} 1).ord.ToType

private lemma zero_lt_omega1 : (0 : Ordinal.{0}) < (Cardinal.aleph.{0} 1).ord :=
  (Cardinal.ord_aleph 1).symm ▸ Ordinal.omega_pos 1

private lemma add_one_lt_omega1 {a : Ordinal.{0}} (ha : a < (Cardinal.aleph.{0} 1).ord) :
    a + 1 < (Cardinal.aleph.{0} 1).ord := by
  rw [Cardinal.lt_ord] at ha ⊢
  rw [Ordinal.card_add, show (1 : Ordinal.{0}).card = 1 by simp]
  have ha1 : Cardinal.aleph.{0} 1 = Order.succ Cardinal.aleph0 := Cardinal.succ_aleph0.symm
  have h1 : (1 : Cardinal.{0}) ≤ Cardinal.aleph0 := by simp
  have hale : a.card ≤ Cardinal.aleph0 := Order.le_of_lt_succ (ha1 ▸ ha)
  exact ha1 ▸ ((add_le_add hale le_rfl).trans (Cardinal.add_eq_left le_rfl h1).le).trans_lt
    (Order.lt_succ Cardinal.aleph0)

private noncomputable def omega1Zero : Omega1 :=
  Ordinal.ToType.mk ⟨0, zero_lt_omega1⟩

private noncomputable def omega1Succ (a : Omega1) : Omega1 :=
  Ordinal.ToType.mk ⟨a.toOrd.1 + 1, add_one_lt_omega1 a.toOrd.2⟩

private lemma lt_omega1Succ (a : Omega1) : a < omega1Succ a := by
  simpa [omega1Succ] using Ordinal.ToType.mk.strictMono
    (show a.toOrd < ⟨a.toOrd.1 + 1, add_one_lt_omega1 a.toOrd.2⟩ from Order.lt_succ a.toOrd.1)

private lemma exists_gt_of_countable_omega1 {S : Set Omega1} (hS : S.Countable) :
    ∃ γ : Omega1, ∀ α ∈ S, α < γ := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨omega1Zero, by simp⟩
  · obtain ⟨f, rfl⟩ := hS.exists_eq_range hne
    have hsup_lt : (⨆ n : ℕ, (f n).toOrd.1) < (Cardinal.aleph.{0} 1).ord :=
      lt_of_lt_of_eq (Ordinal.iSup_lt_omega_one fun n ↦
        lt_of_lt_of_eq (f n).toOrd.2 (Cardinal.ord_aleph 1)) (Cardinal.ord_aleph 1).symm
    let γ : Omega1 := Ordinal.ToType.mk ⟨(⨆ n : ℕ, (f n).toOrd.1) + 1, add_one_lt_omega1 hsup_lt⟩
    refine ⟨γ, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hord : (f n).toOrd.1 < (⨆ k : ℕ, (f k).toOrd.1) + 1 :=
      lt_of_le_of_lt (Ordinal.le_iSup (fun k ↦ (f k).toOrd.1) n) (Order.lt_succ _)
    simpa [γ] using Ordinal.ToType.mk.strictMono
      (show (f n).toOrd < ⟨(⨆ k : ℕ, (f k).toOrd.1) + 1, add_one_lt_omega1 hsup_lt⟩ from hord)

/-- Lexicographically ordered binary sequences indexed by $\omega_1$. -/
private abbrev LexBin : Type := Lex (Omega1 → Bool)

private lemma lexBin_lt_iff {x y : LexBin} :
    x < y ↔ ∃ α : Omega1, (∀ β < α, ofLex x β = ofLex y β) ∧ ofLex x α = false ∧
      ofLex y α = true := by
  change Pi.Lex (· < ·) (fun {_} ↦ (· < ·)) (ofLex x) (ofLex y) ↔ _
  simp [Pi.Lex, Bool.lt_iff]

/-- Every subset of `LexBin` has a least upper bound constructed by well-founded recursion, and if
all elements vanish from coordinate $\gamma$ onward then so does the supremum. -/
private lemma exists_isLUB_lexBin (A : Set LexBin) :
    ∃ s : LexBin, IsLUB A s ∧
      ∀ γ : Omega1, (∀ a ∈ A, ∀ β : Omega1, γ ≤ β → ofLex a β = false) →
        ∀ β : Omega1, γ ≤ β → ofLex s β = false := by
  classical
  let step : (α : Omega1) → (∀ β < α, Bool) → Bool := fun α f ↦
    decide (∃ a ∈ A, (∀ β (hβ : β < α), ofLex a β = f β hβ) ∧ ofLex a α = true)
  let sFun : Omega1 → Bool := WellFoundedLT.fix step
  have hsFun_eq (α : Omega1) :
      sFun α = true ↔ ∃ a ∈ A, (∀ β < α, ofLex a β = sFun β) ∧ ofLex a α = true := by
    have hfix : sFun α = step α (fun β _ ↦ sFun β) := WellFoundedLT.fix_eq step α
    rw [hfix]
    simp [step]
  let s : LexBin := toLex sFun
  refine ⟨s, ⟨fun a ha ↦ ?_, fun u hu ↦ ?_⟩, fun γ hγ β hβ ↦ ?_⟩
  · by_contra hnot
    obtain ⟨α, hprev, hsα, haα⟩ := lexBin_lt_iff.mp (lt_of_not_ge hnot)
    have htrue : sFun α = true := (hsFun_eq α).mpr ⟨a, ha, fun β hβ ↦ (hprev β hβ).symm, haα⟩
    exact Bool.false_ne_true (hsα.symm.trans htrue)
  · by_contra hnot
    obtain ⟨α, hprev, huα, hsα⟩ := lexBin_lt_iff.mp (lt_of_not_ge hnot)
    obtain ⟨a, haA, haprev, haα⟩ := (hsFun_eq α).mp hsα
    have hua : u < a := lexBin_lt_iff.mpr
      ⟨α, fun β hβ ↦ (hprev β hβ).trans (haprev β hβ).symm, huα, haα⟩
    exact hua.not_ge (hu haA)
  · by_contra hne
    have htrue : sFun β = true := by
      cases h : sFun β
      · exact False.elim (hne h)
      · rfl
    obtain ⟨a, haA, -, haβ⟩ := (hsFun_eq β).mp htrue
    exact Bool.false_ne_true ((hγ a haA β hβ).symm.trans haβ)

/-- Hausdorff's $\eta_1$-set: binary $\omega_1$-sequences possessing a last `true` coordinate. -/
private abbrev Eta1Set : Type :=
  {x : LexBin // ∃ γ : Omega1, ofLex x γ = true ∧ ∀ β : Omega1, γ < β → ofLex x β = false}

private noncomputable def eta1Mk (f : Omega1 → Bool) (γ : Omega1) (hγ : f γ = true)
    (hvan : ∀ β : Omega1, γ < β → f β = false) : Eta1Set :=
  ⟨toLex f, γ, hγ, hvan⟩

private lemma eta1_lt_of_upper_lexBin {A : Set LexBin} {b : Eta1Set}
    (hAb : ∀ a ∈ A, a < b.1) {s : LexBin} (hs : IsLUB A s) : s < b.1 := by
  classical
  obtain ⟨γb, hb_true, hb_van⟩ := b.2
  let bPred : LexBin := toLex fun β : Omega1 ↦
    if β < γb then ofLex b.1 β else if β = γb then false else true
  have hbPred_lt : bPred < b.1 := lexBin_lt_iff.mpr
    ⟨γb, fun β hβ ↦ by simp [bPred, hβ], by simp [bPred], hb_true⟩
  have hle_bPred : ∀ a ∈ A, a ≤ bPred := fun a ha ↦ by
    obtain ⟨α, hprev, haα, hbα⟩ := lexBin_lt_iff.mp (hAb a ha)
    have hα_le : α ≤ γb := by
      by_contra hgt
      exact Bool.false_ne_true ((hb_van α (lt_of_not_ge hgt)).symm.trans hbα)
    rcases hα_le.lt_or_eq with hα_lt | hα_eq
    · refine (lexBin_lt_iff.mpr ⟨α, fun β hβ ↦ ?_, haα, ?_⟩).le
      · exact (hprev β hβ).trans (by simp [bPred, hβ.trans hα_lt])
      · simpa [bPred, hα_lt] using hbα
    · by_cases heq : a = bPred
      · exact heq.le
      · rcases lt_or_gt_of_ne heq with hlt | hgt
        · exact hlt.le
        · exfalso
          obtain ⟨δ, -, hbPδ, haδ⟩ := lexBin_lt_iff.mp hgt
          rcases lt_trichotomy δ γb with hlt | rfl | hgt'
          · have hba : ofLex a δ = ofLex b.1 δ := hprev δ (hα_eq.symm ▸ hlt)
            have hbp : ofLex bPred δ = ofLex b.1 δ := by simp [bPred, hlt]
            rw [hbp, ← hba, haδ] at hbPδ
            exact Bool.false_ne_true hbPδ.symm
          · rw [← hα_eq, haα] at haδ
            exact Bool.false_ne_true haδ
          · have hbp : ofLex bPred δ = true := by simp [bPred, not_lt.mpr hgt'.le, hgt'.ne']
            rw [hbp] at hbPδ
            exact Bool.false_ne_true hbPδ.symm
  exact (hs.2 hle_bPred).trans_lt hbPred_lt

/-- Hausdorff's $\eta_1$-separation property: between any two countable sets $A <_s B$ in `Eta1Set`
there exists a nondegenerate open interval $(u, v)$ in `Eta1Set`. -/
private lemma eta1_exists_pair_between {A B : Set Eta1Set} (hA : A.Countable) (hB : B.Countable)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a < b) :
    ∃ u v : Eta1Set, u < v ∧ (∀ a ∈ A, a < u) ∧ (∀ b ∈ B, v < b) := by
  classical
  let lastIdx : Eta1Set → Omega1 := fun x ↦ x.2.choose
  have hlast_van (x : Eta1Set) : ∀ β : Omega1, lastIdx x < β → ofLex x.1 β = false :=
    x.2.choose_spec.2
  have hS_count : (lastIdx '' (A ∪ B)).Countable := (hA.union hB).image lastIdx
  obtain ⟨γ, hγ⟩ := exists_gt_of_countable_omega1 hS_count
  have hvan_AB : ∀ x ∈ A ∪ B, ∀ β : Omega1, γ ≤ β → ofLex x.1 β = false := fun x hx β hβ ↦
    hlast_van x β ((hγ (lastIdx x) (mem_image_of_mem lastIdx hx)).trans_le hβ)
  let A' : Set LexBin := Subtype.val '' A
  obtain ⟨s, hs_lub, hs_van⟩ := exists_isLUB_lexBin A'
  have hs_zero : ∀ β : Omega1, γ ≤ β → ofLex s β = false :=
    hs_van γ (by rintro _ ⟨a, ha, rfl⟩ β hβ; exact hvan_AB a (Or.inl ha) β hβ)
  let uFun : Omega1 → Bool := fun β ↦
    if β < γ then ofLex s β else if β = γ then true else false
  let vFun : Omega1 → Bool := fun β ↦
    if β < γ then ofLex s β else if β = γ ∨ β = omega1Succ γ then true else false
  let u : Eta1Set := eta1Mk uFun γ (by simp [uFun]) fun β hβ ↦ by
    simp [uFun, not_lt.mpr hβ.le, hβ.ne']
  let v : Eta1Set := eta1Mk vFun (omega1Succ γ)
    (by simp [vFun, not_lt.mpr (lt_omega1Succ γ).le]) fun β hβ ↦ by
      have hγβ : γ < β := (lt_omega1Succ γ).trans hβ
      simp [vFun, not_lt.mpr hγβ.le, hγβ.ne', hβ.ne']
  have huv : u < v := by
    change u.1 < v.1
    refine lexBin_lt_iff.mpr ⟨omega1Succ γ, fun β hβ ↦ ?_, ?_, ?_⟩
    · by_cases h1 : β < γ
      · simp [u, v, eta1Mk, uFun, vFun, h1]
      · by_cases h2 : β = γ <;> simp [u, v, eta1Mk, uFun, vFun, h1, h2, hβ.ne]
    · dsimp [u, eta1Mk, uFun]
      simp [not_lt.mpr (lt_omega1Succ γ).le, (lt_omega1Succ γ).ne']
    · dsimp [v, eta1Mk, vFun]
      simp [not_lt.mpr (lt_omega1Succ γ).le]
  have hAu : ∀ a ∈ A, a < u := fun a ha ↦ by
    change a.1 < u.1
    have has : a.1 ≤ s := hs_lub.1 (mem_image_of_mem Subtype.val ha)
    have hsu : s < u.1 := lexBin_lt_iff.mpr
      ⟨γ, fun β hβ ↦ by simp [u, eta1Mk, uFun, hβ], hs_zero γ le_rfl, by simp [u, eta1Mk, uFun]⟩
    exact has.trans_lt hsu
  have hvB : ∀ b ∈ B, v < b := fun b hb ↦ by
    change v.1 < b.1
    have hsb : s < b.1 :=
      eta1_lt_of_upper_lexBin (by rintro _ ⟨a, ha, rfl⟩; exact hAB a ha b hb) hs_lub
    obtain ⟨α, hprev, hsα, hbα⟩ := lexBin_lt_iff.mp hsb
    have hαγ : α < γ := by
      by_contra hge
      exact Bool.false_ne_true ((hvan_AB b (Or.inr hb) α (not_lt.mp hge)).symm.trans hbα)
    exact lexBin_lt_iff.mpr ⟨α, fun β hβ ↦ by
      simpa [v, eta1Mk, vFun, hβ.trans hαγ] using hprev β hβ,
      by simpa [v, eta1Mk, vFun, hαγ] using hsα, hbα⟩
  exact ⟨u, v, huv, hAu, hvB⟩

private instance instDenselyOrderedEta1Set : DenselyOrdered Eta1Set where
  dense a b hab := by
    obtain ⟨u, v, huv, hau, hbu⟩ :=
      eta1_exists_pair_between (countable_singleton a) (countable_singleton b)
        (by rintro _ rfl _ rfl; exact hab)
    exact ⟨u, hau a rfl, huv.trans (hbu b rfl)⟩

private noncomputable def eta1Lower : Eta1Set :=
  eta1Mk (fun β ↦ decide (β = omega1Succ omega1Zero)) (omega1Succ omega1Zero)
    (by simp) (fun _ hβ ↦ by simp [hβ.ne'])

private noncomputable def eta1Upper : Eta1Set :=
  eta1Mk (fun β ↦ decide (β = omega1Zero)) omega1Zero
    (by simp) (fun _ hβ ↦ by simp [hβ.ne'])

private lemma eta1Lower_lt_eta1Upper : eta1Lower < eta1Upper := by
  change eta1Lower.1 < eta1Upper.1
  refine lexBin_lt_iff.mpr ⟨omega1Zero, fun β hβ ↦ ?_, ?_, ?_⟩
  · exfalso
    have h0 : (0 : Ordinal.{0}) ≤ (Ordinal.ToType.mk.symm β).1 := zero_le
    have hlt : (Ordinal.ToType.mk.symm β).1 < (Ordinal.ToType.mk.symm omega1Zero).1 :=
      Ordinal.ToType.mk.symm.strictMono hβ
    have hzero : (Ordinal.ToType.mk.symm omega1Zero).1 = 0 := by
      simp [omega1Zero]
    rw [hzero] at hlt
    exact h0.not_gt hlt
  · simp [eta1Lower, eta1Mk, (lt_omega1Succ omega1Zero).ne]
  · simp [eta1Upper, eta1Mk]

private noncomputable def levyBotCut : DedekindCut Eta1Set :=
  DedekindCut.principal eta1Lower

private noncomputable def levyTopCut : DedekindCut Eta1Set :=
  DedekindCut.principal eta1Upper

private lemma levyBotCut_lt_levyTopCut : levyBotCut < levyTopCut :=
  DedekindCut.principal_lt_principal.mpr eta1Lower_lt_eta1Upper

private abbrev LevyIcc : Type := Set.Icc levyBotCut levyTopCut

private instance instDenselyOrderedDedekindCutEta1 : DenselyOrdered (DedekindCut Eta1Set) :=
  DedekindCut.denselyOrdered_iff.mpr instDenselyOrderedEta1Set

private instance instOrderTopologyLevyIcc : OrderTopology LevyIcc :=
  orderTopology_of_ordConnected

private instance instNontrivialLevyIcc : Nontrivial LevyIcc :=
  ⟨⟨⟨levyBotCut, left_mem_Icc.mpr levyBotCut_lt_levyTopCut.le⟩,
    ⟨levyTopCut, right_mem_Icc.mpr levyBotCut_lt_levyTopCut.le⟩,
    fun h ↦ levyBotCut_lt_levyTopCut.ne (congrArg Subtype.val h)⟩⟩

private instance instIsLinearContinuumLevyIcc : Order.IsLinearContinuum LevyIcc where
  denselyOrdered := ⟨fun x y hxy ↦ by
    obtain ⟨z, hxz, hzy⟩ := exists_between (Subtype.coe_lt_coe.mpr hxy)
    exact ⟨⟨z, x.2.1.trans hxz.le, hzy.le.trans y.2.2⟩, hxz, hzy⟩⟩
  exists_isLUB A hne _ := by
    obtain ⟨a₀, ha₀⟩ := hne
    have himg_ne : (Subtype.val '' A).Nonempty := ⟨a₀.1, a₀, ha₀, rfl⟩
    have himg_bdd : BddAbove (Subtype.val '' A) :=
      ⟨levyTopCut, by rintro _ ⟨a, _, rfl⟩; exact a.2.2⟩
    let s : DedekindCut Eta1Set := sSup (Subtype.val '' A)
    have hs_lub : IsLUB (Subtype.val '' A) s := isLUB_csSup himg_ne himg_bdd
    have hs_mem : s ∈ Set.Icc levyBotCut levyTopCut :=
      ⟨a₀.2.1.trans (hs_lub.1 ⟨a₀, ha₀, rfl⟩),
        hs_lub.2 (by rintro _ ⟨a, _, rfl⟩; exact a.2.2)⟩
    exact ⟨⟨s, hs_mem⟩, .of_image Subtype.coe_le_coe hs_lub⟩

private instance instCompactSpaceLevyIcc : CompactSpace LevyIcc :=
  isCompact_iff_compactSpace.mp isCompact_Icc

private instance instConnectedSpaceLevyIcc : ConnectedSpace LevyIcc :=
  OrderTopology.connectedSpace_iff_nonempty_and_isLinearContinuum.mpr
    ⟨inferInstance, inferInstance⟩

private instance instIsAlmostPSpaceLevyIcc : TopologicalSpace.IsAlmostPSpace LevyIcc := by
  refine ⟨fun G hG ⟨x, hxG⟩ ↦ ?_⟩
  obtain ⟨U, hUo, rfl⟩ := isGδ_iff_eq_iInter_nat.mp hG
  let botPt : LevyIcc := ⟨levyBotCut, left_mem_Icc.mpr levyBotCut_lt_levyTopCut.le⟩
  let topPt : LevyIcc := ⟨levyTopCut, right_mem_Icc.mpr levyBotCut_lt_levyTopCut.le⟩
  have hbot_lt_top : botPt < topPt := levyBotCut_lt_levyTopCut
  have hopen_of_uv {u v : Eta1Set} (huv : u < v)
      (hu_ge : levyBotCut ≤ DedekindCut.principal u)
      (hv_le : DedekindCut.principal v ≤ levyTopCut)
      (hsub : ∀ n : ℕ,
        Set.Ioo (⟨DedekindCut.principal u, hu_ge,
            (DedekindCut.principal_lt_principal.mpr huv).le.trans hv_le⟩ : LevyIcc)
          (⟨DedekindCut.principal v,
            hu_ge.trans (DedekindCut.principal_lt_principal.mpr huv).le, hv_le⟩ : LevyIcc) ⊆
          U n) :
      (interior (⋂ n : ℕ, U n)).Nonempty := by
    let uPt : LevyIcc :=
      ⟨DedekindCut.principal u, hu_ge,
        (DedekindCut.principal_lt_principal.mpr huv).le.trans hv_le⟩
    let vPt : LevyIcc :=
      ⟨DedekindCut.principal v,
        hu_ge.trans (DedekindCut.principal_lt_principal.mpr huv).le, hv_le⟩
    have huvPt : uPt < vPt := DedekindCut.principal_lt_principal.mpr huv
    obtain ⟨w, huw, hwv⟩ := exists_between huvPt
    refine ⟨w, interior_maximal ?_ isOpen_Ioo ⟨huw, hwv⟩⟩
    exact subset_iInter fun n ↦ hsub n
  by_cases hx_bot : x = botPt
  · subst hx_bot
    have hy : ∀ n : ℕ, ∃ b : Eta1Set, eta1Lower < b ∧ b ≤ eta1Upper ∧
        ∀ z : LevyIcc, botPt < z → z.1 < DedekindCut.principal b → z ∈ U n := fun n ↦ by
      have hmem : U n ∈ 𝓝[≥] botPt :=
        mem_nhdsWithin_of_mem_nhds ((hUo n).mem_nhds (mem_iInter.mp hxG n))
      obtain ⟨y, hy_gt, hIco⟩ := (nhdsGE_basis_of_exists_gt ⟨topPt, hbot_lt_top⟩).mem_iff.mp hmem
      obtain ⟨b, hlb, hby⟩ := DedekindCut.lt_iff_exists.mp (show levyBotCut < y.1 from hy_gt)
      refine ⟨b, DedekindCut.principal_lt_principal.mp hlb,
        DedekindCut.principal_le_principal.mp (hby.trans y.2.2), fun z hz_gt hz_lt ↦
          hIco ⟨hz_gt.le, hz_lt.trans_le hby⟩⟩
    choose b hlb hbu hbU using hy
    obtain ⟨u, v, huv, hu_gt, hv_lt⟩ :=
      eta1_exists_pair_between (countable_singleton eta1Lower) (countable_range b)
        (by rintro _ rfl _ ⟨n, rfl⟩; exact hlb n)
    have hlow_u : eta1Lower < u := hu_gt eta1Lower rfl
    have hv_top : DedekindCut.principal v ≤ levyTopCut :=
      DedekindCut.principal_le_principal.mpr ((hv_lt (b 0) ⟨0, rfl⟩).le.trans (hbu 0))
    exact hopen_of_uv huv (DedekindCut.principal_lt_principal.mpr hlow_u).le hv_top
      fun n z ⟨hzu, hzv⟩ ↦ hbU n z ((DedekindCut.principal_lt_principal.mpr hlow_u).trans hzu)
        ((Subtype.coe_lt_coe.mpr hzv).trans
          (DedekindCut.principal_lt_principal.mpr (hv_lt (b n) ⟨n, rfl⟩)))
  · by_cases hx_top : x = topPt
    · subst hx_top
      have hz : ∀ n : ℕ, ∃ a : Eta1Set, a < eta1Upper ∧ eta1Lower ≤ a ∧
          ∀ w : LevyIcc, DedekindCut.principal a < w.1 → w < topPt → w ∈ U n := fun n ↦ by
        have hmem : U n ∈ 𝓝[≤] topPt :=
          mem_nhdsWithin_of_mem_nhds ((hUo n).mem_nhds (mem_iInter.mp hxG n))
        obtain ⟨y, hy_lt, hIoc⟩ := (nhdsLE_basis_of_exists_lt ⟨botPt, hbot_lt_top⟩).mem_iff.mp hmem
        obtain ⟨a, hya, hau⟩ := DedekindCut.lt_iff_exists'.mp (show y.1 < levyTopCut from hy_lt)
        refine ⟨a, DedekindCut.principal_lt_principal.mp hau,
          DedekindCut.principal_le_principal.mp (y.2.1.trans hya), fun w hw_gt hw_lt ↦
            hIoc ⟨hya.trans_lt hw_gt, hw_lt.le⟩⟩
      choose a hau hal haU using hz
      obtain ⟨u, v, huv, hu_gt, hv_lt⟩ :=
        eta1_exists_pair_between (countable_range a) (countable_singleton eta1Upper)
          (by rintro _ ⟨n, rfl⟩ _ rfl; exact hau n)
      have hv_up : v < eta1Upper := hv_lt eta1Upper rfl
      have hlow_u : levyBotCut ≤ DedekindCut.principal u :=
        DedekindCut.principal_le_principal.mpr ((hal 0).trans (hu_gt (a 0) ⟨0, rfl⟩).le)
      exact hopen_of_uv huv hlow_u (DedekindCut.principal_lt_principal.mpr hv_up).le
        fun n w ⟨hwu, hwv⟩ ↦ haU n w
          ((DedekindCut.principal_lt_principal.mpr (hu_gt (a n) ⟨n, rfl⟩)).trans
            (Subtype.coe_lt_coe.mpr hwu))
          (hwv.trans (DedekindCut.principal_lt_principal.mpr hv_up))
    · have hbot_lt_x : botPt < x := lt_of_le_of_ne x.2.1 (Ne.symm hx_bot)
      have hx_lt_top : x < topPt := lt_of_le_of_ne x.2.2 hx_top
      have hmid : ∀ n : ℕ, ∃ a b : Eta1Set,
          DedekindCut.principal a < x.1 ∧ x.1 < DedekindCut.principal b ∧
          eta1Lower ≤ a ∧ b ≤ eta1Upper ∧
          ∀ w : LevyIcc, DedekindCut.principal a < w.1 → w.1 < DedekindCut.principal b →
            w ∈ U n := fun n ↦ by
        obtain ⟨l, r, ⟨hlx, hxr⟩, hIoo⟩ :=
          (mem_nhds_iff_exists_Ioo_subset' ⟨botPt, hbot_lt_x⟩ ⟨topPt, hx_lt_top⟩).mp
            ((hUo n).mem_nhds (mem_iInter.mp hxG n))
        obtain ⟨m₁, hlm₁, hm₁x⟩ := exists_between (show l.1 < x.1 from hlx)
        obtain ⟨a, hla, ham₁⟩ := DedekindCut.lt_iff_exists.mp hlm₁
        obtain ⟨m₂, hxm₂, hm₂r⟩ := exists_between (show x.1 < r.1 from hxr)
        obtain ⟨b, hm₂b, hbr⟩ := DedekindCut.lt_iff_exists'.mp hm₂r
        refine ⟨a, b, ham₁.trans_lt hm₁x, hxm₂.trans_le hm₂b,
          DedekindCut.principal_le_principal.mp (l.2.1.trans hla.le),
          DedekindCut.principal_le_principal.mp (hbr.le.trans r.2.2),
          fun w hwa hwb ↦ hIoo ⟨hla.trans hwa, hwb.trans hbr⟩⟩
      choose a b hax hxb hal hbu habU using hmid
      obtain ⟨u, v, huv, hu_gt, hv_lt⟩ :=
        eta1_exists_pair_between (countable_range a) (countable_range b)
          (by
            rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
            exact DedekindCut.principal_lt_principal.mp ((hax m).trans (hxb n)))
      have hlow_u : levyBotCut ≤ DedekindCut.principal u :=
        DedekindCut.principal_le_principal.mpr ((hal 0).trans (hu_gt (a 0) ⟨0, rfl⟩).le)
      have hv_up : DedekindCut.principal v ≤ levyTopCut :=
        DedekindCut.principal_le_principal.mpr ((hv_lt (b 0) ⟨0, rfl⟩).le.trans (hbu 0))
      exact hopen_of_uv huv hlow_u hv_up fun n w ⟨hwu, hwv⟩ ↦ habU n w
        ((DedekindCut.principal_lt_principal.mpr (hu_gt (a n) ⟨n, rfl⟩)).trans
          (Subtype.coe_lt_coe.mpr hwu))
        ((Subtype.coe_lt_coe.mpr hwv).trans
          (DedekindCut.principal_lt_principal.mpr (hv_lt (b n) ⟨n, rfl⟩)))

/-- **Levy's compact connected totally ordered almost-$P$-space** $X = \beta\mathcal{L}$
(`Positive_Graph-ZDRR.tex`, Section 3.1, lines 931--943, citing Levy 1977, Proposition 2.3),
realized concretely as a nondegenerate closed interval inside the Dedekind completion of
Hausdorff's $\eta_1$-ordered set over $\omega_1$. -/
def LevySpace : Type := LevyIcc

namespace LevySpace

/-- Linear order on `LevySpace`. -/
@[instance_reducible]
noncomputable def linearOrder : LinearOrder LevySpace :=
  inferInstanceAs (LinearOrder LevyIcc)

/-- Order topology on `LevySpace`. -/
@[instance_reducible]
noncomputable def topologicalSpace : TopologicalSpace LevySpace :=
  inferInstanceAs (TopologicalSpace LevyIcc)

/-- Linear order instance on `LevySpace`. -/
noncomputable instance instLinearOrder : LinearOrder LevySpace :=
  LevySpace.linearOrder

/-- Order topology instance on `LevySpace`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace LevySpace :=
  LevySpace.topologicalSpace

/-- `LevySpace` carries its intrinsic order topology. -/
instance instOrderTopology : OrderTopology LevySpace :=
  instOrderTopologyLevyIcc

/-- `LevySpace` is Hausdorff ($T_2$). -/
instance instT2Space : T2Space LevySpace := inferInstance

/-- `LevySpace` is nontrivial (contains distinct endpoints `levyBotCut < levyTopCut`). -/
instance instNontrivial : Nontrivial LevySpace :=
  instNontrivialLevyIcc

/-- `LevySpace` is a linear continuum. -/
instance instIsLinearContinuum : Order.IsLinearContinuum LevySpace :=
  instIsLinearContinuumLevyIcc

/-- `LevySpace` is compact. -/
instance instCompactSpace : CompactSpace LevySpace :=
  instCompactSpaceLevyIcc

/-- `LevySpace` is connected. -/
instance instConnectedSpace : ConnectedSpace LevySpace :=
  instConnectedSpaceLevyIcc

/-- `LevySpace` is an almost-$P$-space: every nonempty $G_\delta$ subset has nonempty interior. -/
instance instIsAlmostPSpace : TopologicalSpace.IsAlmostPSpace LevySpace :=
  instIsAlmostPSpaceLevyIcc

end LevySpace

end LevyConstruction

/-! ### Section 2: Covering Dimension of Finite Powers of Compact Connected Linear Orders -/

section LinearContinuumPowers

variable {L : Type*} [LinearOrder L] [TopologicalSpace L] [OrderTopology L]

private def optIoo (l r : Option L) : Set L :=
  {x : L | (∀ a ∈ l, a < x) ∧ (∀ b ∈ r, x < b)}

private def optIcc (l r : Option L) : Set L :=
  {x : L | (∀ a ∈ l, a ≤ x) ∧ (∀ b ∈ r, x ≤ b)}

private lemma isOpen_optIoo (l r : Option L) : IsOpen (optIoo l r) := by
  have h1 : IsOpen {x : L | ∀ a ∈ l, a < x} := by
    cases l with
    | none => simp
    | some a =>
      have : {x : L | ∀ c ∈ some a, c < x} = Set.Ioi a := by ext x; simp
      rw [this]; exact isOpen_Ioi
  have h2 : IsOpen {x : L | ∀ b ∈ r, x < b} := by
    cases r with
    | none => simp
    | some b =>
      have : {x : L | ∀ c ∈ some b, x < c} = Set.Iio b := by ext x; simp
      rw [this]; exact isOpen_Iio
  exact h1.inter h2

private lemma exists_optIoo_closure_subset [ConnectedSpace L]
    {botL topL : L} (hbot : ∀ x : L, botL ≤ x) (htop : ∀ x : L, x ≤ topL) (hbt : botL < topL)
    {V : Set L} (hVo : IsOpen V) {x : L} (hxV : x ∈ V) :
    ∃ l r : Option L, x ∈ optIoo l r ∧ optIcc l r ⊆ V := by
  have : DenselyOrdered L := (OrderTopology.isLinearContinuum_of_preconnectedSpace).denselyOrdered
  by_cases hxb : x = botL
  · rcases hxb with rfl
    have hmem : V ∈ 𝓝[≥] x := mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds hxV)
    obtain ⟨b, hbb, hIco⟩ := (nhdsGE_basis_of_exists_gt ⟨topL, hbt⟩).mem_iff.mp hmem
    obtain ⟨b', hbb', hb'b⟩ := exists_between hbb
    refine ⟨none, some b', ⟨by simp, by simpa using hbb'⟩, fun y ⟨_, hyb'⟩ ↦ ?_⟩
    exact hIco ⟨hbot y, (hyb' b' rfl).trans_lt hb'b⟩
  · by_cases hxt : x = topL
    · rcases hxt with rfl
      have hmem : V ∈ 𝓝[≤] x := mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds hxV)
      obtain ⟨a, hat, hIoc⟩ := (nhdsLE_basis_of_exists_lt ⟨botL, hbt⟩).mem_iff.mp hmem
      obtain ⟨a', haa', ha't⟩ := exists_between hat
      refine ⟨some a', none, ⟨by simpa using ha't, by simp⟩, fun y ⟨hya', _⟩ ↦ ?_⟩
      exact hIoc ⟨haa'.trans_le (hya' a' rfl), htop y⟩
    · have hbx : botL < x := lt_of_le_of_ne (hbot x) (Ne.symm hxb)
      have hxt' : x < topL := lt_of_le_of_ne (htop x) hxt
      obtain ⟨a, b, ⟨hax, hxb'⟩, hIoo⟩ :=
        (mem_nhds_iff_exists_Ioo_subset' ⟨botL, hbx⟩ ⟨topL, hxt'⟩).mp (hVo.mem_nhds hxV)
      obtain ⟨a', haa', ha'x⟩ := exists_between hax
      obtain ⟨b', hxb'', hb'b⟩ := exists_between hxb'
      refine ⟨some a', some b', ⟨by simpa using ha'x, by simpa using hxb''⟩,
        fun y ⟨hya', hyb'⟩ ↦ hIoo ⟨haa'.trans_le (hya' a' rfl), (hyb' b' rfl).trans_lt hb'b⟩⟩

/-- Shared finite-grid refinement lemma for any finite open cover of `Fin n → L` when `L` is a
compact connected nontrivial LOTS: produces a strictly increasing finite chain
$\bot = t_0 < t_1 < \dots < t_N = \top$ ($N \ge 1$) such that both every open star box around a
grid vertex and every closed grid cell $\prod_i [t_{m_i}, t_{m_i + 1}]$ refine the cover. -/
private lemma exists_fin_chain_grid_refinement [CompactSpace L] [ConnectedSpace L] [Nontrivial L]
    {n k : ℕ} {U : Fin k → Set (Fin n → L)} (hUo : ∀ j, IsOpen (U j))
    (hUcov : (⋃ j, U j) = univ) :
    ∃ (N : ℕ) (hN : 0 < N) (t : Fin (N + 1) ↪o L),
      (∀ x : L, t 0 ≤ x) ∧ (∀ x : L, x ≤ t (Fin.last N)) ∧
      (∀ m : Fin n → Fin (N + 1), ∃ j : Fin k,
        {x : Fin n → L | ∀ i : Fin n,
          (∀ h : 0 < (m i).1, t ⟨(m i).1 - 1, by omega⟩ < x i) ∧
          (∀ h : (m i).1 < N, x i < t ⟨(m i).1 + 1, by omega⟩)} ⊆ U j) ∧
      (∀ m : Fin n → Fin N, ∃ j : Fin k,
        {x : Fin n → L | ∀ i : Fin n,
          t (m i).castSucc ≤ x i ∧ x i ≤ t (m i).succ} ⊆ U j) := by
  classical
  have : DenselyOrdered L := (OrderTopology.isLinearContinuum_of_preconnectedSpace).denselyOrdered
  obtain ⟨botL, -, hbot⟩ := isCompact_univ.exists_isLeast (univ_nonempty (α := L))
  obtain ⟨topL, -, htop⟩ := isCompact_univ.exists_isGreatest (univ_nonempty (α := L))
  have hbot' : ∀ x : L, botL ≤ x := fun x ↦ hbot (mem_univ x)
  have htop' : ∀ x : L, x ≤ topL := fun x ↦ htop (mem_univ x)
  have hbt : botL < topL := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne L
    rcases lt_or_gt_of_ne hxy with h | h
    · exact (hbot' x).trans_lt (h.trans_le (htop' y))
    · exact (hbot' y).trans_lt (h.trans_le (htop' x))
  have hbox : ∀ x : Fin n → L, ∃ (j : Fin k) (l r : Fin n → Option L),
      (∀ i, x i ∈ optIoo (l i) (r i)) ∧
      (Set.univ.pi fun i ↦ optIcc (l i) (r i)) ⊆ U j := fun x ↦ by
    obtain ⟨j, hxj⟩ := mem_iUnion.mp (hUcov ▸ mem_univ x)
    have hmem : U j ∈ 𝓝 x := (hUo j).mem_nhds hxj
    rw [nhds_pi, Filter.mem_pi'] at hmem
    obtain ⟨J, V, hVnhds, hVsub⟩ := hmem
    choose W hWsub hWo hxW using fun i ↦ _root_.mem_nhds_iff.mp (hVnhds i)
    choose l r hxlr hlrsub using fun i ↦
      exists_optIoo_closure_subset hbot' htop' hbt (hWo i) (hxW i)
    refine ⟨j, l, r, hxlr, fun y hy ↦ hVsub fun i _ ↦ hWsub i (hlrsub i (hy i trivial))⟩
  choose idx l r hxlr hlrsub using hbox
  let B : (Fin n → L) → Set (Fin n → L) := fun x ↦ Set.univ.pi fun i ↦ optIoo (l x i) (r x i)
  have hBo (x : Fin n → L) : IsOpen (B x) := isOpen_set_pi finite_univ fun i _ ↦ isOpen_optIoo _ _
  have hBcov : (univ : Set (Fin n → L)) ⊆ ⋃ x, B x :=
    fun x _ ↦ mem_iUnion.mpr ⟨x, fun i _ ↦ hxlr x i⟩
  obtain ⟨S, hScov⟩ := isCompact_univ.elim_finite_subcover B hBo hBcov
  let F : Finset L := {botL, topL} ∪
    S.biUnion fun s ↦ Finset.univ.biUnion fun i : Fin n ↦
      (l s i).toFinset ∪ (r s i).toFinset
  have hbotF : botL ∈ F := Finset.mem_union_left _ (by simp)
  have htopF : topL ∈ F := Finset.mem_union_left _ (by simp)
  have hF_card : 2 ≤ F.card := by
    have hpair : ({botL, topL} : Finset L) ⊆ F := Finset.subset_union_left
    exact (Finset.card_pair hbt.ne).symm.le.trans (Finset.card_le_card hpair)
  let N : ℕ := F.card - 1
  have hN : 0 < N := by omega
  have hF_eq : F.card = N + 1 := by omega
  let t : Fin (N + 1) ↪o L := F.orderEmbOfFin hF_eq
  have hmem_range {a : L} (ha : a ∈ F) : ∃ q : Fin (N + 1), t q = a := by
    have h : a ∈ Set.range t := by rw [Finset.range_orderEmbOfFin]; exact ha
    exact h
  have ht0 : t 0 = botL := by
    obtain ⟨q, hq⟩ := hmem_range hbotF
    exact le_antisymm ((t.monotone (Fin.zero_le q)).trans_eq hq) (hbot' (t 0))
  have htN : t (Fin.last N) = topL := by
    obtain ⟨q, hq⟩ := hmem_range htopF
    exact le_antisymm (htop' (t (Fin.last N))) (hq ▸ t.monotone (Fin.le_last q))
  have hlF {s : Fin n → L} (hs : s ∈ S) (i : Fin n) {a : L} (ha : a ∈ l s i) : a ∈ F := by
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, hs,
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_left _ ?_⟩⟩)
    simpa using ha
  have hrF {s : Fin n → L} (hs : s ∈ S) (i : Fin n) {b : L} (hb : b ∈ r s i) : b ∈ F := by
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, hs,
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_right _ ?_⟩⟩)
    simpa using hb
  refine ⟨N, hN, t, fun x ↦ ht0.symm ▸ hbot' x, fun x ↦ htN.symm ▸ htop' x, fun m ↦ ?_,
    fun m ↦ ?_⟩
  · have hmemS := hScov (mem_univ (fun i ↦ t (m i)))
    simp only [mem_iUnion, exists_prop] at hmemS
    obtain ⟨s, hsS, htm⟩ := hmemS
    refine ⟨idx s, fun x hx ↦ hlrsub s fun i _ ↦ ?_⟩
    have htmi : t (m i) ∈ optIoo (l s i) (r s i) := htm i trivial
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨q, hq⟩ := hmem_range (hlF hsS i ha)
      have hq_lt : q.1 < (m i).1 := t.strictMono.lt_iff_lt.mp (hq.symm ▸ htmi.1 a ha)
      have hqm : q ≤ ⟨(m i).1 - 1, by omega⟩ := by change q.1 ≤ (m i).1 - 1; omega
      exact (hq ▸ (t.monotone hqm).trans_lt ((hx i).1 (by omega))).le
    · obtain ⟨q, hq⟩ := hmem_range (hrF hsS i hb)
      have hq_gt : (m i).1 < q.1 := t.strictMono.lt_iff_lt.mp (hq.symm ▸ htmi.2 b hb)
      have hmq : ⟨(m i).1 + 1, by omega⟩ ≤ q := by change (m i).1 + 1 ≤ q.1; omega
      exact (hq ▸ ((hx i).2 (by omega)).trans_le (t.monotone hmq)).le
  · choose p hp using fun i : Fin n ↦
      exists_between (t.strictMono (show (m i).castSucc < (m i).succ from Fin.castSucc_lt_succ))
    have hmemS := hScov (mem_univ p)
    simp only [mem_iUnion, exists_prop] at hmemS
    obtain ⟨s, hsS, hpB⟩ := hmemS
    refine ⟨idx s, fun x hx ↦ hlrsub s fun i _ ↦ ?_⟩
    have hpi : p i ∈ optIoo (l s i) (r s i) := hpB i trivial
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨q, hq⟩ := hmem_range (hlF hsS i ha)
      have hq_lt : q.1 < (m i).succ.1 :=
        t.strictMono.lt_iff_lt.mp (hq.symm ▸ (hpi.1 a ha).trans (hp i).2)
      have hqm : q ≤ (m i).castSucc := by change q.1 ≤ (m i).1; simp at hq_lt; omega
      exact hq ▸ (t.monotone hqm).trans (hx i).1
    · obtain ⟨q, hq⟩ := hmem_range (hrF hsS i hb)
      have hq_gt : (m i).castSucc.1 < q.1 :=
        t.strictMono.lt_iff_lt.mp (hq.symm ▸ (hp i).1.trans (hpi.2 b hb))
      have hmq : (m i).succ ≤ q := by change (m i).1 + 1 ≤ q.1; simp at hq_gt; omega
      exact hq ▸ (hx i).2.trans (t.monotone hmq)

private lemma continuous_finset_sum_real {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_prod_real {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hprod : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [hprod]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Upper bound on $\dim(L^n)$** (`Positive_Graph-ZDRR.tex`, lines 967--991): for any compact
connected nontrivial linearly ordered topological space $L$ and every $n \in \mathbb{N}$,
`HasCoveringDimLE (Fin n → L) n`. -/
theorem hasCoveringDimLE_pi_fin_of_compact_connected [CompactSpace L] [ConnectedSpace L]
    [Nontrivial L] (n : ℕ) : HasCoveringDimLE (Fin n → L) n := by
  classical
  intro k U hUo hUcov
  obtain ⟨N, -, t, -, -, hstar, -⟩ := exists_fin_chain_grid_refinement hUo hUcov
  choose φ hφ_zero hφ_one hφ_range using fun j : Fin N ↦
    exists_continuous_zero_one_of_isClosed (isClosed_Iic (a := t j.castSucc))
      (isClosed_Ici (a := t j.succ))
      (disjoint_left.mpr fun x h1 h2 ↦
        (t.strictMono (show j.castSucc < j.succ from Fin.castSucc_lt_succ)).not_ge (h2.trans h1))
  let θ : L → ℝ := fun x ↦ ∑ j : Fin N, φ j x
  have hθ_cont : Continuous θ := continuous_finset_sum_real _ fun j _ ↦ (φ j).continuous
  have hθ_nonneg (x : L) : 0 ≤ θ x := Finset.sum_nonneg fun j _ ↦ (hφ_range j x).1
  have hθ_le (x : L) : θ x ≤ (N : ℝ) := by
    calc θ x ≤ ∑ _j : Fin N, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ (hφ_range j x).2
      _ = (N : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one]
  have hθ_star (m : Fin (N + 1)) (x : L)
      (hlo : (m.1 : ℝ) - 1 < θ x) (hhi : θ x < (m.1 : ℝ) + 1) :
      (∀ h : 0 < m.1, t ⟨m.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.2⟩ < x) ∧
      (∀ h : m.1 < N, x < t ⟨m.1 + 1, Nat.succ_lt_succ h⟩) := by
    refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
    · by_contra hle
      have hxle : x ≤ t ⟨m.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.2⟩ := not_lt.mp hle
      have hsum_le : θ x ≤ (m.1 - 1 : ℕ) := by
        have hzero : ∀ j : Fin N, ¬ j.1 < m.1 - 1 → φ j x = 0 := fun j hj ↦ by
          apply hφ_zero j
          exact hxle.trans (t.monotone
            (show (⟨m.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.2⟩ : Fin (N + 1)) ≤ j.castSucc
              from Nat.le_of_not_lt hj))
        calc θ x = ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < m.1 - 1), φ j x := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              split_ifs with hj
              · rfl
              · exact hzero j hj
          _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < m.1 - 1), (1 : ℝ) :=
              Finset.sum_le_sum fun j _ ↦ (hφ_range j x).2
          _ = ((Finset.univ.filter (fun j : Fin N ↦ j.1 < m.1 - 1)).card : ℝ) := by simp
          _ ≤ ((m.1 - 1 : ℕ) : ℝ) := by
              exact_mod_cast (by
                have hcard : (Finset.univ.filter (fun j : Fin N ↦ j.1 < m.1 - 1)).card ≤
                    (Finset.range (m.1 - 1)).card := by
                  refine Finset.card_le_card_of_injOn Fin.val (fun j hj ↦ ?_)
                    (fun _ _ _ _ h ↦ Fin.ext h)
                  exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
                simpa using hcard)
      have hcast : ((m.1 - 1 : ℕ) : ℝ) = (m.1 : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt hm), Nat.cast_one]
      linarith
    · by_contra hge
      have hlex : t ⟨m.1 + 1, Nat.succ_lt_succ hm⟩ ≤ x := not_lt.mp hge
      have hsum_ge : ((m.1 + 1 : ℕ) : ℝ) ≤ θ x := by
        have hone : ∀ j : Fin N, j.1 ≤ m.1 → φ j x = 1 := fun j hj ↦ by
          apply hφ_one j
          exact (t.monotone
            (show j.succ ≤ (⟨m.1 + 1, Nat.succ_lt_succ hm⟩ : Fin (N + 1)) from
              Nat.succ_le_succ hj)).trans hlex
        let A : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ j.1 ≤ m.1)
        have hA_card : A.card = m.1 + 1 := by
          have hbij : A.card = (Finset.range (m.1 + 1)).card := by
            refine Finset.card_bij (fun j _ ↦ j.1)
              (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2))
              (fun _ _ _ _ h ↦ Fin.ext h)
              (fun r hr ↦ ⟨⟨r, by have := Finset.mem_range.mp hr; omega⟩,
                Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, Nat.le_of_lt_succ (Finset.mem_range.mp hr)⟩, rfl⟩)
          simpa using hbij
        calc ((m.1 + 1 : ℕ) : ℝ) = ∑ _j ∈ A, (1 : ℝ) := by simp [hA_card]
          _ = ∑ j ∈ A, φ j x :=
              Finset.sum_congr rfl fun j hj ↦ (hone j (Finset.mem_filter.mp hj).2).symm
          _ ≤ ∑ j : Fin N, φ j x :=
              Finset.sum_le_univ_sum_of_nonneg fun j ↦ (hφ_range j x).1
      push_cast at hsum_ge
      linarith
  let Q := Set.Icc (0 : Fin n → ℝ) (fun _ : Fin n ↦ (N : ℝ))
  let Θ : (Fin n → L) → Q := fun x ↦
    ⟨fun i ↦ θ (x i), fun i ↦ hθ_nonneg (x i), fun i ↦ hθ_le (x i)⟩
  have hΘ_cont : Continuous Θ :=
    (continuous_pi fun i ↦ hθ_cont.comp (continuous_apply i)).subtype_mk _
  let e := (Fintype.equivFin (Fin n → Fin (N + 1))).symm
  let K := Fintype.card (Fin n → Fin (N + 1))
  let W : Fin K → Set Q := fun r ↦
    {y : Q | ∀ i : Fin n, ((e r i).1 : ℝ) - 1 < y.1 i ∧ y.1 i < ((e r i).1 : ℝ) + 1}
  have hWo (r : Fin K) : IsOpen (W r) := by
    have heq : W r = ⋂ i : Fin n,
        ((fun y : Q ↦ y.1 i) ⁻¹' Set.Ioo (((e r i).1 : ℝ) - 1) (((e r i).1 : ℝ) + 1)) := by
      ext y; simp [W]
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_Ioo.preimage ((continuous_apply i).comp continuous_subtype_val)
  have hWcov : (⋃ r : Fin K, W r) = univ := eq_univ_of_forall fun y ↦ by
    let m : Fin n → Fin (N + 1) := fun i ↦
      ⟨Nat.floor (y.1 i), Nat.lt_succ_of_le (Nat.floor_le_of_le (y.2.2 i))⟩
    refine mem_iUnion.mpr ⟨e.symm m, fun i ↦ ?_⟩
    rw [e.apply_symm_apply]
    have hfl_le : ((m i).1 : ℝ) ≤ y.1 i := Nat.floor_le (y.2.1 i)
    have hfl_lt : y.1 i < ((m i).1 : ℝ) + 1 := Nat.lt_floor_add_one (y.1 i)
    exact ⟨by linarith, hfl_lt⟩
  obtain ⟨V, hVo, hVW, hVcov, hVcard⟩ :=
    hasCoveringDimLE_Icc_pi n 0 (fun _ ↦ (N : ℝ)) K W hWo hWcov
  refine exists_open_shrinking_of_refinement (W := fun r : Fin K ↦ Θ ⁻¹' V r)
    (fun r ↦ (hVo r).preimage hΘ_cont) (fun r ↦ ?_)
    (by rw [← preimage_iUnion, hVcov, preimage_univ]) (fun x ↦ hVcard (Θ x))
  obtain ⟨j, hj⟩ := hstar (e r)
  exact ⟨j, fun x hx ↦ hj fun i ↦ hθ_star (e r i) (x i) (hVW r hx i).1 (hVW r hx i).2⟩

private noncomputable def hatWeight (r : ℕ) (s : ℝ) : ℝ :=
  max 0 (1 - |s - (r : ℝ)|)

private lemma hatWeight_nonneg (r : ℕ) (s : ℝ) : 0 ≤ hatWeight r s :=
  le_max_left 0 _

private lemma continuous_hatWeight (r : ℕ) : Continuous (hatWeight r) :=
  continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).abs)

private lemma hatWeight_eq_zero_of_one_le_abs {r : ℕ} {s : ℝ} (h : 1 ≤ |s - (r : ℝ)|) :
    hatWeight r s = 0 :=
  max_eq_left (by linarith)

private lemma hatWeight_pos_iff {r : ℕ} {s : ℝ} : 0 < hatWeight r s ↔ |s - (r : ℝ)| < 1 := by
  simp [hatWeight, lt_max_iff]

private lemma sum_hatWeight_eq_one {N : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hsN : s ≤ (N : ℝ)) :
    ∑ r : Fin (N + 1), hatWeight r.1 s = 1 := by
  by_cases hs_top : s = (N : ℝ)
  · subst hs_top
    rw [Finset.sum_eq_single (Fin.last N)]
    · simp [hatWeight]
    · intro r _ hne
      have hlt : r.1 < N := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp r.2)
        (fun h ↦ hne (Fin.ext h))
      apply hatWeight_eq_zero_of_one_le_abs
      have h1 : (r.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hlt
      rw [abs_of_nonneg (by linarith)]; linarith
    · simp
  · have hs_lt : s < (N : ℝ) := lt_of_le_of_ne hsN hs_top
    let k : ℕ := Nat.floor s
    have hk_lt : k < N := (Nat.floor_lt hs0).mpr hs_lt
    have hk_le : (k : ℝ) ≤ s := Nat.floor_le hs0
    have hlt_k1 : s < (k : ℝ) + 1 := Nat.lt_floor_add_one s
    let r₀ : Fin (N + 1) := ⟨k, by omega⟩
    let r₁ : Fin (N + 1) := ⟨k + 1, by omega⟩
    have hr_ne : r₀ ≠ r₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [r₀, r₁] at this; omega
    have hzero : ∀ r : Fin (N + 1),
        r ∉ ({r₀, r₁} : Finset (Fin (N + 1))) → hatWeight r.1 s = 0 := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      have hneq0 : r.1 ≠ k := fun h ↦ hr.1 (Fin.ext h)
      have hneq1 : r.1 ≠ k + 1 := fun h ↦ hr.2 (Fin.ext h)
      apply hatWeight_eq_zero_of_one_le_abs
      rcases lt_or_gt_of_ne hneq0 with hlt | hgt
      · have h1 : (r.1 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
        rw [abs_of_nonneg (by linarith)]; linarith
      · have h2 : (k : ℝ) + 2 ≤ (r.1 : ℝ) := by exact_mod_cast (show k + 2 ≤ r.1 by omega)
        rw [abs_of_nonpos (by linarith)]; linarith
    rw [← Finset.sum_subset (Finset.subset_univ {r₀, r₁}) (fun r _ hr ↦ hzero r hr),
      Finset.sum_pair hr_ne]
    have h0 : hatWeight r₀.1 s = 1 - (s - (k : ℝ)) := by
      dsimp [hatWeight, r₀]
      rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
    have h1 : hatWeight r₁.1 s = s - (k : ℝ) := by
      dsimp [hatWeight, r₁]
      push_cast
      rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
      ring
    linarith

private lemma isSelfAdjoint_ofReal_continuousMap {X : Type*} [TopologicalSpace X] (h : C(X, ℝ)) :
    IsSelfAdjoint
      (⟨fun x ↦ (h x : ℂ), Complex.continuous_ofReal.comp h.continuous⟩ : C(X, ℂ)) := by
  rw [IsSelfAdjoint]
  ext x
  exact Complex.conj_ofReal (h x)

/-- **Lower bound on $\dim(L^n)$** (`Positive_Graph-ZDRR.tex`, lines 967--991): for any compact
connected nontrivial linearly ordered topological space $L$ and every $n \in \mathbb{N}$,
`¬ HasCoveringDimLT (Fin n → L) n`. -/
theorem not_hasCoveringDimLT_pi_fin_of_compact_connected [CompactSpace L] [ConnectedSpace L]
    [Nontrivial L] (n : ℕ) : ¬ HasCoveringDimLT (Fin n → L) n := by
  classical
  cases n with
  | zero =>
    rw [hasCoveringDimLT_zero_iff, not_isEmpty_iff]
    exact ⟨fun i ↦ i.elim0⟩
  | succ m =>
    intro hdim
    have hRR : HasRealRankLE C(Fin (m + 1) → L, ℂ) m :=
      hasRealRankLE_continuousMap_iff_hasCoveringDimLE.mpr hdim
    obtain ⟨botL, -, hbot⟩ := isCompact_univ.exists_isLeast (univ_nonempty (α := L))
    obtain ⟨topL, -, htop⟩ := isCompact_univ.exists_isGreatest (univ_nonempty (α := L))
    have hbot' : ∀ x : L, botL ≤ x := fun x ↦ hbot (mem_univ x)
    have htop' : ∀ x : L, x ≤ topL := fun x ↦ htop (mem_univ x)
    have hbt : botL < topL := by
      obtain ⟨x, y, hxy⟩ := exists_pair_ne L
      rcases lt_or_gt_of_ne hxy with h | h
      · exact (hbot' x).trans_lt (h.trans_le (htop' y))
      · exact (hbot' y).trans_lt (h.trans_le (htop' x))
    obtain ⟨φ, hφ0, hφ1, _⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton (x := botL)) (isClosed_singleton (x := topL))
      (disjoint_singleton.mpr hbt.ne)
    let a : Fin (m + 1) → C(Fin (m + 1) → L, ℂ) := fun i ↦
      ⟨fun x ↦ ((2 * φ (x i) - 1 : ℝ) : ℂ),
        Complex.continuous_ofReal.comp
          ((continuous_const.mul (φ.continuous.comp (continuous_apply i))).sub continuous_const)⟩
    have ha_sa (i : Fin (m + 1)) : IsSelfAdjoint (a i) :=
      isSelfAdjoint_ofReal_continuousMap
        (⟨fun (x : Fin (m + 1) → L) ↦ 2 * φ (x i) - 1,
          (continuous_const.mul (φ.continuous.comp (continuous_apply i))).sub continuous_const⟩ :
          C(Fin (m + 1) → L, ℝ))
    obtain ⟨b, hb_sa, hb_dist, hb_unit⟩ :=
      hasRealRankLE_iff.mp hRR a ha_sa (1 / 2) (by norm_num)
    let g : (Fin (m + 1) → L) → (Fin (m + 1) → ℝ) := fun x i ↦ (b i x).re
    have hg_cont : Continuous g :=
      continuous_pi fun i ↦ Complex.continuous_re.comp (b i).continuous
    have hg_dist (x : Fin (m + 1) → L) (i : Fin (m + 1)) :
        |(2 * φ (x i) - 1) - g x i| < 1 / 2 := by
      have hre : ((b i x).re : ℂ) = b i x :=
        Complex.conj_eq_iff_re.mp (congrFun (congrArg DFunLike.coe (hb_sa i).star_eq) x)
      have hsub : (a i - b i) x = (((2 * φ (x i) - 1) - g x i : ℝ) : ℂ) := by
        change ((2 * φ (x i) - 1 : ℝ) : ℂ) - b i x = (((2 * φ (x i) - 1) - g x i : ℝ) : ℂ)
        rw [← hre]
        push_cast
        ring
      have hle : ‖(a i - b i) x‖ ≤ ‖a i - b i‖ := ContinuousMap.norm_coe_le_norm (a i - b i) x
      rw [hsub, Complex.norm_real, Real.norm_eq_abs] at hle
      exact lt_of_le_of_lt hle (hb_dist i)
    have hg_neg {x : Fin (m + 1) → L} {i : Fin (m + 1)} (hx : x i = botL) : g x i < -(1 / 2) := by
      have hlt := hg_dist x i
      have hφb : φ (x i) = 0 := by rw [hx]; exact hφ0 (mem_singleton botL)
      rw [hφb, mul_zero, zero_sub, abs_lt] at hlt
      linarith
    have hg_pos {x : Fin (m + 1) → L} {i : Fin (m + 1)} (hx : x i = topL) : 1 / 2 < g x i := by
      have hlt := hg_dist x i
      have hφt : φ (x i) = 1 := by rw [hx]; exact hφ1 (mem_singleton topL)
      rw [hφt, mul_one, show (2 : ℝ) - 1 = 1 by ring, abs_lt] at hlt
      linarith
    have hg_ne (x : Fin (m + 1) → L) : g x ≠ 0 := by
      intro hg0
      obtain ⟨u, hu⟩ := hb_unit
      have h1 : (∑ i : Fin (m + 1), b i ^ 2) x * (↑u⁻¹ : C(Fin (m + 1) → L, ℂ)) x = 1 := by
        have h := congrFun (congrArg DFunLike.coe (Units.mul_inv u)) x
        simpa [hu] using h
      have hbx (i : Fin (m + 1)) : b i x = 0 := by
        have hre : ((b i x).re : ℂ) = b i x :=
          Complex.conj_eq_iff_re.mp (congrFun (congrArg DFunLike.coe (hb_sa i).star_eq) x)
        have h0 : ((b i) x).re = 0 := congrFun hg0 i
        rw [← hre, h0, Complex.ofReal_zero]
      have hsum0 : (∑ i : Fin (m + 1), b i ^ 2) x = 0 := by simp [hbx]
      rw [hsum0, zero_mul] at h1
      exact zero_ne_one h1
    obtain ⟨x₀, -, hx₀_min⟩ :=
      isCompact_univ.exists_isMinOn (univ_nonempty (α := Fin (m + 1) → L))
        (continuous_norm.comp hg_cont).continuousOn
    let δ : ℝ := ‖g x₀‖
    have hδ_pos : 0 < δ := norm_pos_iff.mpr (hg_ne x₀)
    have hδ_le (x : Fin (m + 1) → L) : δ ≤ ‖g x‖ := hx₀_min (mem_univ x)
    let Uraw : (Fin (m + 1) → L) → Set (Fin (m + 1) → L) :=
      fun x ↦ {y | ‖g y - g x‖ < δ / 4}
    have hUraw_open (x : Fin (m + 1) → L) : IsOpen (Uraw x) :=
      isOpen_lt (hg_cont.sub continuous_const).norm continuous_const
    have hUraw_cov : (univ : Set (Fin (m + 1) → L)) ⊆ ⋃ x, Uraw x :=
      fun x _ ↦ mem_iUnion.mpr ⟨x, by simp [Uraw, hδ_pos]⟩
    obtain ⟨S, hScov⟩ := isCompact_univ.elim_finite_subcover Uraw hUraw_open hUraw_cov
    let eS := S.equivFin.symm
    let U : Fin S.card → Set (Fin (m + 1) → L) := fun r ↦ Uraw (eS r).1
    have hUo (r : Fin S.card) : IsOpen (U r) := hUraw_open (eS r).1
    have hUcov : (⋃ r : Fin S.card, U r) = univ := eq_univ_of_forall fun x ↦ by
      have hx := hScov (mem_univ x)
      simp only [mem_iUnion, exists_prop] at hx
      obtain ⟨s, hs, hxs⟩ := hx
      exact mem_iUnion.mpr ⟨eS.symm ⟨s, hs⟩, by simpa [U] using hxs⟩
    obtain ⟨N, hN, t, ht0_le, htN_ge, -, hgrid⟩ := exists_fin_chain_grid_refinement hUo hUcov
    have ht0_eq : t 0 = botL := le_antisymm (ht0_le botL) (hbot' (t 0))
    have htN_eq : t (Fin.last N) = topL := le_antisymm (htop' (t (Fin.last N))) (htN_ge topL)
    have hbox_osc (c : Fin (m + 1) → Fin N) {u v : Fin (m + 1) → L}
        (hu : ∀ i, t (c i).castSucc ≤ u i ∧ u i ≤ t (c i).succ)
        (hv : ∀ i, t (c i).castSucc ≤ v i ∧ v i ≤ t (c i).succ) :
        ‖g u - g v‖ < δ / 2 := by
      obtain ⟨r, hr⟩ := hgrid c
      have huU : ‖g u - g (eS r).1‖ < δ / 4 := hr hu
      have hvU : ‖g v - g (eS r).1‖ < δ / 4 := hr hv
      calc ‖g u - g v‖ = ‖(g u - g (eS r).1) - (g v - g (eS r).1)‖ := by abel_nf
        _ ≤ ‖g u - g (eS r).1‖ + ‖g v - g (eS r).1‖ := norm_sub_le _ _
        _ < δ / 4 + δ / 4 := add_lt_add huU hvU
        _ = δ / 2 := by ring
    let w : (Fin (m + 1) → Fin (N + 1)) → (Fin (m + 1) → ℝ) → ℝ :=
      fun α y ↦ ∏ i : Fin (m + 1), hatWeight (α i).1 (y i)
    have hw_nonneg (α : Fin (m + 1) → Fin (N + 1)) (y : Fin (m + 1) → ℝ) : 0 ≤ w α y :=
      Finset.prod_nonneg fun i _ ↦ hatWeight_nonneg _ _
    have hw_sum {y : Fin (m + 1) → ℝ} (hy : y ∈ cubeSet (N : ℝ) (m + 1)) :
        ∑ α : Fin (m + 1) → Fin (N + 1), w α y = 1 := by
      have hprod :
          (∏ i : Fin (m + 1), ∑ r : Fin (N + 1), hatWeight r.1 (y i)) =
            ∑ α : Fin (m + 1) → Fin (N + 1), ∏ i : Fin (m + 1), hatWeight (α i).1 (y i) :=
        Finset.prod_univ_sum (t := fun _ : Fin (m + 1) ↦ (Finset.univ : Finset (Fin (N + 1))))
          (f := fun i r ↦ hatWeight r.1 (y i))
      rw [← hprod]
      exact Finset.prod_eq_one fun i _ ↦ sum_hatWeight_eq_one (hy i).1 (hy i).2
    let G : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun y j ↦
      ∑ α : Fin (m + 1) → Fin (N + 1), w α y * g (fun i ↦ t (α i)) j
    have hG_cont : Continuous G := continuous_pi fun j ↦
      continuous_finset_sum_real _ fun α _ ↦
        (continuous_finset_prod_real _ fun i _ ↦
          (continuous_hatWeight (α i).1).comp (continuous_apply i)).mul continuous_const
    have hG_neg {y : Fin (m + 1) → ℝ} (hy : y ∈ cubeSet (N : ℝ) (m + 1))
        {j : Fin (m + 1)} (hyj : y j = 0) : G y j < 0 := by
      have hle : G y j ≤ -(1 / 2) := by
        calc G y j = ∑ α, w α y * g (fun i ↦ t (α i)) j := rfl
          _ ≤ ∑ α, w α y * (-(1 / 2)) := Finset.sum_le_sum fun α _ ↦ by
              by_cases hw0 : w α y = 0
              · simp [hw0]
              · have hw_pos : 0 < w α y := lt_of_le_of_ne (hw_nonneg α y) (Ne.symm hw0)
                have hhat_pos : 0 < hatWeight (α j).1 (y j) := by
                  by_contra hnp
                  have h0 : hatWeight (α j).1 (y j) = 0 :=
                    le_antisymm (not_lt.mp hnp) (hatWeight_nonneg _ _)
                  exact hw0 (Finset.prod_eq_zero (Finset.mem_univ j) h0)
                have hαj0 : α j = 0 := by
                  have hlt := hatWeight_pos_iff.mp hhat_pos
                  rw [hyj, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)] at hlt
                  have hnat : (α j).1 < 1 := by exact_mod_cast hlt
                  exact Fin.ext (by simp only [Fin.val_zero]; omega)
                have hgx : g (fun i ↦ t (α i)) j < -(1 / 2) :=
                  hg_neg (show t (α j) = botL by rw [hαj0, ht0_eq])
                exact mul_le_mul_of_nonneg_left hgx.le hw_pos.le
          _ = (∑ α, w α y) * (-(1 / 2)) := (Finset.sum_mul _ _ _).symm
          _ = -(1 / 2) := by rw [hw_sum hy, one_mul]
      linarith
    have hG_pos {y : Fin (m + 1) → ℝ} (hy : y ∈ cubeSet (N : ℝ) (m + 1))
        {j : Fin (m + 1)} (hyj : y j = (N : ℝ)) : 0 < G y j := by
      have hge : 1 / 2 ≤ G y j := by
        calc (1 / 2 : ℝ) = (∑ α, w α y) * (1 / 2) := by rw [hw_sum hy, one_mul]
          _ = ∑ α, w α y * (1 / 2) := Finset.sum_mul _ _ _
          _ ≤ ∑ α, w α y * g (fun i ↦ t (α i)) j := Finset.sum_le_sum fun α _ ↦ by
              by_cases hw0 : w α y = 0
              · simp [hw0]
              · have hw_pos : 0 < w α y := lt_of_le_of_ne (hw_nonneg α y) (Ne.symm hw0)
                have hhat_pos : 0 < hatWeight (α j).1 (y j) := by
                  by_contra hnp
                  have h0 : hatWeight (α j).1 (y j) = 0 :=
                    le_antisymm (not_lt.mp hnp) (hatWeight_nonneg _ _)
                  exact hw0 (Finset.prod_eq_zero (Finset.mem_univ j) h0)
                have hαjN : α j = Fin.last N := by
                  have hlt := hatWeight_pos_iff.mp hhat_pos
                  have hα_le : ((α j).1 : ℝ) ≤ (N : ℝ) := by
                    exact_mod_cast Nat.lt_succ_iff.mp (α j).2
                  rw [hyj, abs_of_nonneg (by linarith)] at hlt
                  have hle : N ≤ (α j).1 := by
                    by_contra! hltN
                    have : ((α j).1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hltN
                    linarith
                  exact Fin.ext (le_antisymm (Nat.lt_succ_iff.mp (α j).2) hle)
                have hgx : 1 / 2 < g (fun i ↦ t (α i)) j :=
                  hg_pos (show t (α j) = topL by rw [hαjN, htN_eq])
                exact mul_le_mul_of_nonneg_left hgx.le hw_pos.le
      linarith
    have hG_ne {y : Fin (m + 1) → ℝ} (hy : y ∈ cubeSet (N : ℝ) (m + 1)) : G y ≠ 0 := by
      let c : Fin (m + 1) → Fin N := fun i ↦
        ⟨min (Nat.floor (y i)) (N - 1), by omega⟩
      have hc_mem (i : Fin (m + 1)) : ((c i).1 : ℝ) ≤ y i ∧ y i ≤ ((c i).1 : ℝ) + 1 := by
        dsimp [c]
        by_cases hfl : Nat.floor (y i) ≤ N - 1
        · rw [min_eq_left hfl]
          exact ⟨Nat.floor_le (hy i).1, (Nat.lt_floor_add_one (y i)).le⟩
        · rw [min_eq_right (by omega : N - 1 ≤ Nat.floor (y i))]
          have hge : (N : ℝ) ≤ y i := by
            have : N ≤ Nat.floor (y i) := by omega
            exact (Nat.cast_le.mpr this).trans (Nat.floor_le (hy i).1)
          have hsub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
          rw [hsub]
          exact ⟨by linarith [(hy i).2], by linarith [(hy i).2]⟩
      let v₀ : Fin (m + 1) → L := fun i ↦ t (c i).castSucc
      have hv₀_box : ∀ i, t (c i).castSucc ≤ v₀ i ∧ v₀ i ≤ t (c i).succ := fun i ↦
        ⟨le_rfl, t.monotone (Fin.castSucc_lt_succ).le⟩
      have hv₀_norm : δ ≤ ‖g v₀‖ := hδ_le v₀
      have hex_j : ∃ j : Fin (m + 1), δ ≤ |g v₀ j| := by
        by_contra! hall
        have hlt : ‖g v₀‖ < δ := (pi_norm_lt_iff hδ_pos).mpr fun j ↦ by
          simpa [Real.norm_eq_abs] using hall j
        linarith
      obtain ⟨j, hj⟩ := hex_j
      have hdiff_le : |G y j - g v₀ j| ≤ δ / 2 := by
        have hrew : G y j - g v₀ j =
            ∑ α : Fin (m + 1) → Fin (N + 1), w α y * (g (fun i ↦ t (α i)) j - g v₀ j) := by
          simp only [G, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum hy, one_mul]
        rw [hrew]
        calc |∑ α, w α y * (g (fun i ↦ t (α i)) j - g v₀ j)|
            ≤ ∑ α, |w α y * (g (fun i ↦ t (α i)) j - g v₀ j)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ α, w α y * (δ / 2) := Finset.sum_le_sum fun α _ ↦ by
              by_cases hw0 : w α y = 0
              · simp [hw0]
              · have hw_pos : 0 < w α y := lt_of_le_of_ne (hw_nonneg α y) (Ne.symm hw0)
                rw [abs_mul, abs_of_nonneg hw_pos.le]
                refine mul_le_mul_of_nonneg_left ?_ hw_pos.le
                have hα_box : ∀ i, t (c i).castSucc ≤ t (α i) ∧ t (α i) ≤ t (c i).succ := fun i ↦ by
                  have hhat_pos : 0 < hatWeight (α i).1 (y i) := by
                    by_contra hnp
                    have h0 : hatWeight (α i).1 (y i) = 0 :=
                      le_antisymm (not_lt.mp hnp) (hatWeight_nonneg _ _)
                    exact hw0 (Finset.prod_eq_zero (Finset.mem_univ i) h0)
                  have habs := abs_lt.mp (hatWeight_pos_iff.mp hhat_pos)
                  have hci := hc_mem i
                  have hle1 : (c i).1 ≤ (α i).1 := by
                    by_contra! hlt
                    have : ((α i).1 : ℝ) + 1 ≤ ((c i).1 : ℝ) := by exact_mod_cast hlt
                    linarith
                  have hle2 : (α i).1 ≤ (c i).1 + 1 := by
                    by_contra! hgt
                    have : ((c i).1 : ℝ) + 2 ≤ ((α i).1 : ℝ) := by exact_mod_cast hgt
                    linarith
                  exact ⟨t.monotone (show (c i).castSucc ≤ α i from hle1),
                    t.monotone (show α i ≤ (c i).succ from hle2)⟩
                have hosc := hbox_osc c hα_box hv₀_box
                have hcoord : |g (fun i ↦ t (α i)) j - g v₀ j| ≤
                    ‖g (fun i ↦ t (α i)) - g v₀‖ := by
                  simpa [Real.norm_eq_abs] using norm_le_pi_norm (g (fun i ↦ t (α i)) - g v₀) j
                exact hcoord.trans hosc.le
          _ = (∑ α, w α y) * (δ / 2) := (Finset.sum_mul _ _ _).symm
          _ = δ / 2 := by rw [hw_sum hy, one_mul]
      intro hG0
      have hGj0 : G y j = 0 := congrFun hG0 j
      rw [hGj0, zero_sub, abs_neg] at hdiff_le
      linarith
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    let T : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) :=
      fun y j ↦ min (N : ℝ) (max 0 (y j - G y j))
    have hT_cont : Continuous T := continuous_pi fun j ↦
      continuous_const.min
        (continuous_const.max ((continuous_apply j).sub ((continuous_apply j).comp hG_cont)))
    have hT_maps : MapsTo T (cubeSet (N : ℝ) (m + 1)) (cubeSet (N : ℝ) (m + 1)) :=
      fun y _ j ↦ ⟨le_min hNpos.le (le_max_left 0 _), min_le_left (N : ℝ) _⟩
    let f : C(cubeSet (N : ℝ) (m + 1), cubeSet (N : ℝ) (m + 1)) :=
      ⟨hT_maps.restrict T _ _, (hT_cont.comp continuous_subtype_val).subtype_mk _⟩
    obtain ⟨⟨y, hy_cube⟩, hfy⟩ := TauCeti.brouwerFixedPoint_compactConvex
      (isCompact_cubeSet (N : ℝ) (m + 1)) (convex_cubeSet (N : ℝ) (m + 1))
      (cubeSet_nonempty hNpos.le (m + 1)) f
    have hy_fix (j : Fin (m + 1)) : min (N : ℝ) (max 0 (y j - G y j)) = y j :=
      congrFun (congrArg Subtype.val hfy) j
    have hGy0 : G y = 0 := funext fun j ↦ by
      rcases lt_trichotomy (G y j) 0 with hlt | heq | hgt
      · have hmax : max 0 (y j - G y j) = y j - G y j :=
          max_eq_right (by linarith [(hy_cube j).1])
        have hfix := hy_fix j
        rw [hmax] at hfix
        have hyN : y j = (N : ℝ) := by
          rcases le_total (N : ℝ) (y j - G y j) with hle | hge
          · rw [min_eq_left hle] at hfix; exact hfix.symm
          · rw [min_eq_right hge] at hfix; linarith
        linarith [hG_pos hy_cube hyN]
      · exact heq
      · have hmin : min (N : ℝ) (max 0 (y j - G y j)) = max 0 (y j - G y j) :=
          min_eq_right (max_le hNpos.le (by linarith [(hy_cube j).2]))
        have hfix := hy_fix j
        rw [hmin] at hfix
        have hy0 : y j = 0 := by
          rcases le_total 0 (y j - G y j) with hle | hge
          · rw [max_eq_right hle] at hfix; linarith
          · rw [max_eq_left hge] at hfix; exact hfix.symm
        linarith [hG_neg hy_cube hy0]
    exact hG_ne hy_cube hGy0

/-- **Covering dimension of finite powers of a compact connected nontrivial LOTS**
(`Positive_Graph-ZDRR.tex`, lines 967--991): for every compact connected nontrivial linearly
ordered topological space $L$ and every $n \in \mathbb{N}$, $\dim(L^n) = n$. -/
theorem coveringDim_pi_fin_eq [CompactSpace L] [ConnectedSpace L] [Nontrivial L] (n : ℕ) :
    coveringDim (Fin n → L) = n :=
  coveringDim_eq n
    (hasCoveringDimLE_pi_fin_of_compact_connected n)
    (not_hasCoveringDimLT_pi_fin_of_compact_connected n)

end LinearContinuumPowers

/-! ### Section 3: Theorem 3.2 and Remark 3.1 (Arbitrary Finite $ZDRR$) -/

section Theorem3_2

/-- Covering dimension of finite powers of Levy's space: $\dim(\mathrm{LevySpace}^n) = n$
(`Positive_Graph-ZDRR.tex`, line 990). -/
theorem coveringDim_levySpace_pow (n : ℕ) :
    coveringDim (Fin n → LevySpace) = n :=
  coveringDim_pi_fin_eq n

/-- Real rank of $C(\mathrm{LevySpace}^n, \mathbb{C})$:
$RR(C(\mathrm{LevySpace}^n)) = n$ (`Positive_Graph-ZDRR.tex`, lines 1000--1013). -/
theorem realRank_continuousMap_levySpace_pow (n : ℕ) :
    realRank C(Fin n → LevySpace, ℂ) = n := by
  have h := realRank_continuousMap_eq_coveringDim (X := Fin n → LevySpace)
  rw [coveringDim_levySpace_pow n] at h
  exact WithBot.coe_inj.mp h

/-- **Theorem 3.2** (`Positive_Graph-ZDRR.tex`, lines 1017--1029, explicit formula):
for every $n \in \mathbb{N}$, $ZDRR(C(\mathrm{LevySpace}^n)) = n$ and
$RR(C(\mathrm{LevySpace}^n)) = n$. -/
theorem zeroDivisorRealRank_continuousMap_levySpace_pow (n : ℕ) :
    zeroDivisorRealRank C(Fin n → LevySpace, ℂ) = n := by
  have : TopologicalSpace.IsAlmostPSpace (Fin n → LevySpace) := isAlmostPSpace_pi_fin n
  rw [zeroDivisorRealRank_continuousMap_eq_realRank_of_isAlmostPSpace,
    realRank_continuousMap_levySpace_pow n]

/-- **Theorem 3.2 and Remark 3.1** (`Positive_Graph-ZDRR.tex`, lines 1017--1040):
for every $n \in \mathbb{N}$ (in particular every positive integer $n$), there exists a compact
Hausdorff space $X_n$ such that the unital commutative $C^*$-algebra $A_n = C(X_n, \mathbb{C})$
satisfies $ZDRR(A_n) = n$ (and $RR(A_n) = n$). -/
theorem exists_commCStarAlgebra_zeroDivisorRealRank_eq (n : ℕ) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X),
      zeroDivisorRealRank C(X, ℂ) = n ∧ realRank C(X, ℂ) = n :=
  ⟨Fin n → LevySpace, inferInstance, inferInstance, inferInstance,
    zeroDivisorRealRank_continuousMap_levySpace_pow n,
    realRank_continuousMap_levySpace_pow n⟩

end Theorem3_2

/-! ### Section 4: Theorem 3.3 ($ZDRR(C(X \times [0, 1])) = 0$) -/

section Theorem3_3

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

private abbrev RatUnitPair : Type :=
  {pq : ℚ × ℚ // (0 : ℝ) ≤ (pq.1 : ℝ) ∧ (pq.1 : ℝ) < (pq.2 : ℝ) ∧ (pq.2 : ℝ) ≤ 1}

private def badSet (f : C(X × I, ℝ)) (pq : RatUnitPair) : Set C(I, ℝ) :=
  {v : C(I, ℝ) | ∃ x : X, ∀ t : I,
    (pq.1.1 : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ (pq.1.2 : ℝ) → f (x, t) + v t = 0}

omit [T2Space X] in
private lemma isClosed_badSet (f : C(X × I, ℝ)) (pq : RatUnitPair) :
    IsClosed (badSet f pq) := by
  let S : Set (X × C(I, ℝ)) :=
    ⋂ t : I, ⋂ (_ : (pq.1.1 : ℝ) ≤ (t : ℝ)), ⋂ (_ : (t : ℝ) ≤ (pq.1.2 : ℝ)),
      {p : X × C(I, ℝ) | f (p.1, t) + p.2 t = 0}
  have heval (t : I) : Continuous (fun v : C(I, ℝ) ↦ v t) :=
    Metric.continuous_iff.mpr fun v ε hε ↦
      ⟨ε, hε, fun u huv ↦ (ContinuousMap.dist_apply_le_dist t).trans_lt huv⟩
  have hS_closed : IsClosed S :=
    isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_eq
        ((f.continuous.comp (continuous_fst.prodMk continuous_const)).add
          ((heval t).comp continuous_snd))
        continuous_const
  have himg : Prod.snd '' S = badSet f pq := by
    ext v
    simp [S, badSet]
  rw [← himg]
  exact isClosedMap_snd_of_compactSpace S hS_closed

omit [T2Space X] in
private lemma dense_compl_badSet (f : C(X × I, ℝ)) (pq : RatUnitPair) :
    Dense (badSet f pq)ᶜ := by
  rw [Metric.dense_iff]
  intro v₀ δ hδ
  let p : ℝ := (pq.1.1 : ℝ)
  let q : ℝ := (pq.1.2 : ℝ)
  have hp0 : 0 ≤ p := pq.2.1
  have hpq : p < q := pq.2.2.1
  have hq1 : q ≤ 1 := pq.2.2.2
  let pI : I := ⟨p, hp0, hpq.le.trans hq1⟩
  let U : Set (X × I) := {y : X × I | |f y - f (y.1, pI)| < δ / 4}
  have hUo : IsOpen U :=
    isOpen_lt ((f.continuous.sub (f.continuous.comp
      (continuous_fst.prodMk continuous_const))).abs) continuous_const
  have hslice : (univ : Set X) ×ˢ ({pI} : Set I) ⊆ U := by
    rintro ⟨x, t⟩ ⟨-, rfl⟩
    change |f (x, pI) - f (x, pI)| < δ / 4
    rw [sub_self, abs_zero]
    linarith
  obtain ⟨V, W, -, hWo, hV, hpW, hUW⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hUo hslice
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hWo pI (hpW (mem_singleton pI))
  let η : ℝ := min (q - p) (r / 2)
  have hη_pos : 0 < η := lt_min (sub_pos.mpr hpq) (half_pos hr_pos)
  have hη_le_qp : η ≤ q - p := min_le_left _ _
  have hη_lt_r : η < r := (min_le_right _ _).trans_lt (half_lt_self hr_pos)
  let t₁ : I := ⟨p + η, by linarith, by linarith⟩
  have ht₁_mem : t₁ ∈ W := hr_sub (by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    change |(p + η) - p| < r
    rw [add_sub_cancel_left, abs_of_pos hη_pos]
    exact hη_lt_r)
  have hosc_f (x : X) : |f (x, t₁) - f (x, pI)| < δ / 4 :=
    hUW (mk_mem_prod (hV (mem_univ x)) ht₁_mem)
  have hosc_bad {v : C(I, ℝ)} (hv : v ∈ badSet f pq) : |v t₁ - v pI| < δ / 4 := by
    obtain ⟨x, hx⟩ := hv
    have hp_eq : f (x, pI) + v pI = 0 := hx pI le_rfl hpq.le
    have ht₁_eq : f (x, t₁) + v t₁ = 0 := hx t₁ (by change p ≤ p + η; linarith)
      (by change p + η ≤ q; linarith)
    have hsub : v t₁ - v pI = -(f (x, t₁) - f (x, pI)) := by linarith
    rw [hsub, abs_neg]
    exact hosc_f x
  by_cases h0 : δ / 4 ≤ |v₀ t₁ - v₀ pI|
  · exact ⟨v₀, Metric.mem_ball_self hδ, fun hv₀ ↦ not_lt_of_ge h0 (hosc_bad hv₀)⟩
  · push Not at h0
    let w : C(I, ℝ) :=
      ⟨fun t ↦ (3 * δ / 4) * max 0 (1 - |(t : ℝ) - (p + η)| / η),
        continuous_const.mul (continuous_const.max (continuous_const.sub
          (((continuous_subtype_val.sub continuous_const).abs).div_const η)))⟩
    have hw_norm_le : ‖w‖ ≤ 3 * δ / 4 := by
      refine (ContinuousMap.norm_le w (by positivity)).mpr fun t ↦ ?_
      have h1 : 0 ≤ max (0 : ℝ) (1 - |(t : ℝ) - (p + η)| / η) := le_max_left 0 _
      have h2 : max (0 : ℝ) (1 - |(t : ℝ) - (p + η)| / η) ≤ 1 :=
        max_le zero_le_one (sub_le_self 1 (div_nonneg (abs_nonneg _) hη_pos.le))
      rw [Real.norm_eq_abs]
      dsimp [w]
      rw [abs_of_nonneg (mul_nonneg (by positivity) h1)]
      exact mul_le_of_le_one_right (by positivity) h2
    have hwp : w pI = 0 := by
      change (3 * δ / 4) * max 0 (1 - |p - (p + η)| / η) = 0
      have habs : |p - (p + η)| = η := by
        rw [show p - (p + η) = -η by ring, abs_neg, abs_of_pos hη_pos]
      rw [habs, div_self hη_pos.ne', sub_self, max_self, mul_zero]
    have hwt₁ : w t₁ = 3 * δ / 4 := by
      change (3 * δ / 4) * max 0 (1 - |(p + η) - (p + η)| / η) = 3 * δ / 4
      rw [sub_self, abs_zero, zero_div, sub_zero, max_eq_right zero_le_one, mul_one]
    let v : C(I, ℝ) := v₀ + w
    refine ⟨v, ?_, fun hv ↦ ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, show v - v₀ = w by simp [v]]
      linarith
    · have hv_diff : v t₁ - v pI = (v₀ t₁ - v₀ pI) + 3 * δ / 4 := by
        change (v₀ t₁ + w t₁) - (v₀ pI + w pI) = (v₀ t₁ - v₀ pI) + 3 * δ / 4
        rw [hwp, hwt₁]
        ring
      have hge : δ / 2 < |v t₁ - v pI| := by
        have hlt := abs_lt.mp h0
        have hpos : δ / 2 < (v₀ t₁ - v₀ pI) + 3 * δ / 4 := by linarith
        rw [hv_diff, abs_of_pos (by linarith)]
        exact hpos
      linarith [hosc_bad hv]

/-- **Theorem 3.3** (, `Positive_Graph-ZDRR.tex`, lines 1044--1081,
threshold form): for every compact Hausdorff space $X$,
$ZDRR(C(X \times [0, 1])) \le 0$. -/
theorem hasZeroDivisorRealRankLE_zero_continuousMap_prod_unitInterval :
    HasZeroDivisorRealRankLE C(X × I, ℂ) 0 := by
  rw [hasZeroDivisorRealRankLE_iff]
  intro a ha ε hε
  let f : C(X × I, ℝ) := ⟨fun y ↦ (a 0 y).re, Complex.continuous_re.comp (a 0).continuous⟩
  have hdense : Dense (⋂ pq : RatUnitPair, (badSet f pq)ᶜ) :=
    dense_iInter_of_isOpen (fun pq ↦ (isClosed_badSet f pq).isOpen_compl)
      (fun pq ↦ dense_compl_badSet f pq)
  obtain ⟨v, hv_ball, hv_good⟩ :=
    hdense.inter_open_nonempty (Metric.ball (0 : C(I, ℝ)) ε) Metric.isOpen_ball
      ⟨0, Metric.mem_ball_self hε⟩
  have hv_norm : ‖v‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hv_ball
  let b₀ : C(X × I, ℂ) :=
    ⟨fun y ↦ ((f y + v y.2 : ℝ) : ℂ),
      Complex.continuous_ofReal.comp
        (f.continuous.add (v.continuous.comp continuous_snd))⟩
  refine ⟨fun _ ↦ b₀, fun _ ↦ isSelfAdjoint_ofReal_continuousMap
    ⟨fun y ↦ f y + v y.2, f.continuous.add (v.continuous.comp continuous_snd)⟩,
    Fin.forall_fin_one.mpr ?_, ?_⟩
  · refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (norm_nonneg v)).mpr fun y ↦ ?_) hv_norm
    have hre : ((a 0 y).re : ℂ) = a 0 y :=
      Complex.conj_eq_iff_re.mp (congrFun (congrArg DFunLike.coe (ha 0).star_eq) y)
    have hsub : (a 0 - b₀) y = ((-(v y.2) : ℝ) : ℂ) := by
      change a 0 y - ((f y + v y.2 : ℝ) : ℂ) = ((-(v y.2) : ℝ) : ℂ)
      rw [← hre]
      change ((f y : ℝ) : ℂ) - ((f y + v y.2 : ℝ) : ℂ) = ((-(v y.2) : ℝ) : ℂ)
      push_cast
      ring
    rw [hsub, Complex.norm_real, norm_neg]
    exact ContinuousMap.norm_coe_le_norm v y.2
  · rw [Fin.sum_univ_one, isNonZeroDivisor_continuousMap_iff_interior_zeroSet_eq_empty]
    refine eq_empty_iff_forall_notMem.mpr fun ⟨x₀, t₀⟩ hmem ↦ ?_
    obtain ⟨W, hW_sub, hWo, hxtW⟩ := mem_interior.mp hmem
    obtain ⟨V, J, hVo, hJo, hx₀V, ht₀J, hVJ⟩ := isOpen_prod_iff.mp hWo x₀ t₀ hxtW
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hJo t₀ ht₀J
    have hlo_lt_hi : max (0 : ℝ) ((t₀ : ℝ) - r) < min (1 : ℝ) ((t₀ : ℝ) + r) := by
      have ht0 := t₀.2.1
      have ht1 := t₀.2.2
      simp only [lt_min_iff, max_lt_iff]
      exact ⟨⟨zero_lt_one, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    obtain ⟨p, hlp, hpm⟩ := exists_rat_btwn hlo_lt_hi
    obtain ⟨q, hpq, hqr⟩ := exists_rat_btwn hpm
    let pq : RatUnitPair := ⟨(p, q),
      (le_max_left 0 _).trans hlp.le,
      hpq,
      hqr.le.trans (min_le_left 1 _)⟩
    have hv_bad : v ∈ badSet f pq := ⟨x₀, fun t hpt htq ↦ by
      have ht_ball : t ∈ Metric.ball t₀ r := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
        have h1 : (t₀ : ℝ) - r < (p : ℝ) := lt_of_le_of_lt (le_max_right 0 _) hlp
        have h2 : (q : ℝ) < (t₀ : ℝ) + r := lt_of_lt_of_le hqr (min_le_right 1 _)
        exact ⟨by linarith, by linarith⟩
      have hsq0 : (b₀ ^ 2) (x₀, t) = 0 := hW_sub (hVJ ⟨hx₀V, hr_sub ht_ball⟩)
      change (b₀ (x₀, t)) ^ 2 = 0 at hsq0
      rw [sq_eq_zero_iff] at hsq0
      change ((f (x₀, t) + v t : ℝ) : ℂ) = 0 at hsq0
      exact Complex.ofReal_eq_zero.mp hsq0⟩
    exact mem_iInter.mp hv_good pq hv_bad

/-- **Theorem 3.3** (, `Positive_Graph-ZDRR.tex`, lines 1044--1081):
for every compact Hausdorff space $X$, $ZDRR(C(X \times [0, 1])) = 0$. -/
theorem zeroDivisorRealRank_continuousMap_prod_unitInterval_eq_zero :
    zeroDivisorRealRank C(X × I, ℂ) = 0 :=
  zeroDivisorRealRank_eq_zero_iff.mpr hasZeroDivisorRealRankLE_zero_continuousMap_prod_unitInterval

end Theorem3_3

/-! ### Section 5: Corollary 3.1 (Arbitrarily Large Gap Between $ZDRR$ and $RR$) -/

section Corollary3_1

/-- **Corollary 3.1** (, `Positive_Graph-ZDRR.tex`, lines 1083--1100, explicit
space $Y_n = \mathrm{LevySpace}^n \times [0, 1]$):
$ZDRR(C(Y_n)) = 0$ and $RR(C(Y_n)) \ge n$. -/
theorem zeroDivisorRealRank_and_realRank_levySpace_pow_prod_unitInterval (n : ℕ) :
    zeroDivisorRealRank C((Fin n → LevySpace) × I, ℂ) = 0 ∧
      (n : ℕ∞) ≤ realRank C((Fin n → LevySpace) × I, ℂ) := by
  refine ⟨zeroDivisorRealRank_continuousMap_prod_unitInterval_eq_zero, ?_⟩
  let ι : (Fin n → LevySpace) → (Fin n → LevySpace) × I := fun x ↦ (x, 0)
  have hι : IsClosedEmbedding ι :=
    (continuous_id.prodMk continuous_const).isClosedEmbedding fun _ _ h ↦ congrArg Prod.fst h
  have hdim_le : coveringDim (Fin n → LevySpace) ≤ coveringDim ((Fin n → LevySpace) × I) :=
    hι.coveringDim_le
  rw [coveringDim_levySpace_pow n,
    ← realRank_continuousMap_eq_coveringDim (X := (Fin n → LevySpace) × I)] at hdim_le
  exact WithBot.coe_le_coe.mp hdim_le

/-- **Corollary 3.1** (, `Positive_Graph-ZDRR.tex`, lines 1083--1100,
existential form): for every $n \in \mathbb{N}$ (in particular every positive integer $n$), there
is a compact Hausdorff space $Y_n$ with $ZDRR(C(Y_n)) = 0$ and $RR(C(Y_n)) \ge n$. -/
theorem exists_compact_t2_zeroDivisorRealRank_eq_zero_and_le_realRank (n : ℕ) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T2Space Y),
      zeroDivisorRealRank C(Y, ℂ) = 0 ∧ (n : ℕ∞) ≤ realRank C(Y, ℂ) :=
  ⟨(Fin n → LevySpace) × I, inferInstance, inferInstance, inferInstance,
    zeroDivisorRealRank_and_realRank_levySpace_pow_prod_unitInterval n⟩

end Corollary3_1

end Papers.arxiv_2610_15160

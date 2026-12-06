module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Immanuel Bomze, Chiara Faccio, Francesco
   Rinaldi, Giovanni Spisso, "The Maximum Clique Problem under Adversarial Uncertainty: a
   min-max approach", arXiv:2601.05644, https://arxiv.org/abs/2601.05644. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05644.KKT
import Mathlib.Basic.Real.Basic

/-!
# Exact Penalization, Common-Clique Local/Global Optimality, and Stable Global Minimizers

Local and global optimality on the common-clique union `Δ^0_ε`, exact penalty thresholds for the
binary-restricted and continuous min-max formulations, and stable global minimizers in Immanuel
Bomze, Chiara Faccio, Francesco Rinaldi, and Giovanni Spisso, *"The Maximum Clique Problem under
Adversarial Uncertainty: a min-max approach"* (`arXiv:2601.05644`, `v1`).

## Main declarations
- `epiDeltaZero`, `isMinOn_epiDeltaZero_iff`, `isLocalMinOn_epiDeltaZero_iff`, `prop2`,
  `maximum_card_iff`, `maximum_globalMin_iff`.
- `intFeasibleDomain`, `penaltyThreshold`, `th_intequiv`, `IsStableGlobalMin`,
  `isMinOn_feasibleDomain_of_isMaximumCommonClique`, `equivstable`, `exists_stableGlobalMin_fin3`.

## Source correspondence
Corresponds to `template.tex` Section 2.2 (eq. (23), Proposition 3, lines 725–738) and
Section 2.3 (Proposition 4, eq. (24), Theorem 1, Definition 1, Theorem 2, lines 741–829).

## Formalization Notes

- `th_intequiv` (Theorem 1, `template.tex:765–771`) and `equivstable` (Theorem 2,
  `template.tex:804–811`) include the explicit domain/totalization guard `2 ≤ Fintype.card V`
  implicitly required by `1 / (2(n - 1))` in `penaltyThreshold` (`template.tex:768, 807`).
-/

public section
open Filter Set Finset
open scoped BigOperators Matrix RealInnerProductSpace Topology
namespace Papers.arxiv_2601_05644

/-! ### 1. Epigraphic Equivalence and Local Minimizers on the Common-Clique Union -/
section DeltaZeroLocalMin
/-- Epigraphic feasible set `{p ∈ deltaZero V 𝒰 ε × ℝ | ∀ G ∈ 𝒰, gU β γ G p.1 ≤ p.2}`. -/
def epiDeltaZero (V : Type*) [Fintype V] (𝒰 : Finset (SimpleGraph V)) (β γ ε : ℝ) :
    Set (StateVec V × ℝ) := {p | p.1 ∈ deltaZero V 𝒰 ε ∧ ∀ G ∈ 𝒰, gU β γ G p.1 ≤ p.2}
variable {V : Type*} [Fintype V]
/-- Definitional unfolding of `epiDeltaZero`. -/
theorem epiDeltaZero_def (𝒰 : Finset (SimpleGraph V)) (β γ ε : ℝ) : epiDeltaZero V 𝒰 β γ ε =
    {p : StateVec V × ℝ | p.1 ∈ deltaZero V 𝒰 ε ∧ ∀ G ∈ 𝒰, gU β γ G p.1 ≤ p.2} := by
  unfold epiDeltaZero; rfl
/-- Membership characterization for `epiDeltaZero V 𝒰 β γ ε`. -/
@[simp, grind =] theorem mem_epiDeltaZero_iff {𝒰 : Finset (SimpleGraph V)} {β γ ε : ℝ}
    {p : StateVec V × ℝ} : p ∈ epiDeltaZero V 𝒰 β γ ε ↔
      p.1 ∈ deltaZero V 𝒰 ε ∧ ∀ G ∈ 𝒰, gU β γ G p.1 ≤ p.2 := by
  rw [epiDeltaZero_def, Set.mem_ofPred_eq]
/-- Global minimizer equivalence between `(z, ν) ↦ ν` on `epiDeltaZero V 𝒰 β γ ε` and `objG`. -/
theorem isMinOn_epiDeltaZero_iff {𝒰 : Finset (SimpleGraph V)} (h𝒰 : 𝒰.Nonempty) (β γ ε : ℝ)
    {z : StateVec V} : IsMinOn (fun p : StateVec V × ℝ ↦ p.2) (epiDeltaZero V 𝒰 β γ ε)
      (z, objG 𝒰 h𝒰 β γ z) ↔ IsMinOn (objG 𝒰 h𝒰 β γ) (deltaZero V 𝒰 ε) z := by
  refine ⟨fun hmin w hw ↦ @hmin (w, objG 𝒰 h𝒰 β γ w)
    (mem_epiDeltaZero_iff.2 ⟨hw, fun G hG ↦ gU_le_objG h𝒰 β γ hG w⟩), fun hmin p hp ↦ ?_⟩
  obtain ⟨hp1, hp2⟩ := mem_epiDeltaZero_iff.1 hp
  exact (show objG 𝒰 h𝒰 β γ z ≤ objG 𝒰 h𝒰 β γ p.1 from hmin hp1).trans ((objG_le_iff h𝒰 β γ).2 hp2)
/-- Local minimizer equivalence between `(z, ν) ↦ ν` on `epiDeltaZero V 𝒰 β γ ε` and `objG`. -/
theorem isLocalMinOn_epiDeltaZero_iff {𝒰 : Finset (SimpleGraph V)} (h𝒰 : 𝒰.Nonempty) (β γ ε : ℝ)
    {z : StateVec V} : IsLocalMinOn (fun p : StateVec V × ℝ ↦ p.2) (epiDeltaZero V 𝒰 β γ ε)
      (z, objG 𝒰 h𝒰 β γ z) ↔ IsLocalMinOn (objG 𝒰 h𝒰 β γ) (deltaZero V 𝒰 ε) z := by
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff,
    IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]; refine ⟨fun hloc ↦ ?_, fun hloc ↦ ?_⟩
  · filter_upwards [(continuous_id.prodMk (continuous_objG 𝒰 h𝒰 β γ)).tendsto z hloc] with w hw hd
    exact hw (mem_epiDeltaZero_iff.2 ⟨hd, fun G hG ↦ gU_le_objG h𝒰 β γ hG w⟩)
  · filter_upwards [continuous_fst.tendsto (z, objG 𝒰 h𝒰 β γ z) hloc] with p hp hp_epi
    exact (hp (mem_epiDeltaZero_iff.1 hp_epi).1).trans
      ((objG_le_iff h𝒰 β γ).2 (mem_epiDeltaZero_iff.1 hp_epi).2)

omit [Fintype V] in private lemma indicatorVec_bin (C : Finset V) (i : V) :
    indicatorVec C i = 0 ∨ indicatorVec C i = 1 := by
  classical rw [indicatorVec_apply]; split_ifs <;> simp
private lemma charVec_indicatorVec_mem_deltaZero {𝒰 : Finset (SimpleGraph V)} {ε : ℝ}
    (hεle : ε ≤ 1 / (Fintype.card V : ℝ)) {C : Finset V}
    (hC : IsCommonClique 𝒰 (C : Set V)) (hC_ne : C.Nonempty) :
    WithLp.toLp 2 (charVec C, indicatorVec C) ∈ deltaZero V 𝒰 ε :=
  mem_deltaZero_iff.2 ⟨charVec_indicatorVec_mem_feasibleDomain hC_ne hεle,
    by change supp (charVec C) = supp (indicatorVec C); rw [supp_charVec, supp_indicatorVec],
    by change IsCommonClique 𝒰 (supp (indicatorVec C) : Set V); rwa [supp_indicatorVec]⟩
private lemma eq_indicatorVec_of_binary_of_supp_eq {y : EuclideanSpace ℝ V} {C : Finset V}
    (hy : ∀ i : V, y i = 0 ∨ y i = 1) (hsupp : supp y = C) : y = indicatorVec C := by
  classical ext i; rw [indicatorVec_apply]; split_ifs with hi
  exacts [(hy i).resolve_left (mem_supp_iff.1 (hsupp.symm ▸ hi)),
    not_not.1 fun hne ↦ hi (hsupp ▸ mem_supp_iff.2 hne)]
private lemma strict_localMin_of_isMaximalCommonClique {𝒰 : Finset (SimpleGraph V)}
    (h𝒰 : 𝒰.Nonempty) (β : ℝ) {γ ε : ℝ} (hεpos : 0 < ε) (hεle : ε ≤ 1 / (Fintype.card V : ℝ))
    (hγ : 0 < γ) {C : Finset V} (hC : IsMaximalCommonClique 𝒰 (C : Set V)) (hC_ne : C.Nonempty) :
    let zStar : StateVec V := WithLp.toLp 2 (charVec C, indicatorVec C)
    ∀ᶠ w in 𝓝[deltaZero V 𝒰 ε \ {zStar}] zStar, objG 𝒰 h𝒰 β γ zStar < objG 𝒰 h𝒰 β γ w := by
  classical
  dsimp only; let zStar : StateVec V := WithLp.toLp 2 (charVec C, indicatorVec C)
  let bad := Finset.univ.filter fun C' : Finset V ↦ IsCommonClique 𝒰 (C' : Set V) ∧ ¬ C ⊆ C'
  let K : Set (StateVec V) := ⋃ C' ∈ bad, faceSet V ε C'
  have hK : IsClosed K := bad.finite_toSet.isClosed_biUnion fun C' _ ↦ isClosed_faceSet hεpos C'
  have hzK : zStar ∉ K := by
    simp only [K, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, bad]
    rintro ⟨C', ⟨_, hnot⟩, hz_f⟩; have hsub := (mem_faceSet_iff.1 hz_f).2.2
    change supp (indicatorVec C) ⊆ C' at hsub; rw [supp_indicatorVec] at hsub; exact hnot hsub
  rw [eventually_nhdsWithin_iff]; filter_upwards [hK.isOpen_compl.mem_nhds hzK] with w hw_c hw_diff
  obtain ⟨hw_d0, hw_ne⟩ : w ∈ deltaZero V 𝒰 ε ∧ w ≠ zStar := (by simpa using hw_diff)
  obtain ⟨hw_feas, hw_supp, hw_cl⟩ := mem_deltaZero_iff.1 hw_d0; have hCC' : C ⊆ supp w.snd := by
    by_contra hnot; exact hw_c (Set.mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_univ _,
      hw_cl, hnot⟩) (mem_faceSet_iff.2 ⟨hw_feas, hw_supp, Finset.Subset.rfl⟩))
  exact (prop1_a h𝒰 β hεle hγ (isMaximalCommonClique_iff.1 hC).1 hC_ne).2.1 w (mem_faceSet_iff.2
    ⟨hw_feas, hw_supp, fun x hx ↦ (isMaximalCommonClique_iff.1 hC).2 (supp w.snd : Set V) hw_cl
      (by exact_mod_cast hCC') hx⟩) hw_ne

/-- Characterization of local minimizers of `objG` on `deltaZero V 𝒰 ε` via maximal common cliques,
together with strict local optimality. -/
theorem prop2 {𝒰 : Finset (SimpleGraph V)} (h𝒰 : 𝒰.Nonempty) (β : ℝ) {γ ε : ℝ} (hεpos : 0 < ε)
    (hεle : ε ≤ 1 / (Fintype.card V : ℝ)) (hγ : 0 < γ) {z : StateVec V} (hz : z ∈ deltaZero V 𝒰 ε) :
    (IsLocalMinOn (objG 𝒰 h𝒰 β γ) (deltaZero V 𝒰 ε) z ↔ ∃ C : Finset V,
      IsMaximalCommonClique 𝒰 (C : Set V) ∧ z.fst = charVec C ∧ z.snd = indicatorVec C) ∧
    (IsLocalMinOn (objG 𝒰 h𝒰 β γ) (deltaZero V 𝒰 ε) z ↔ (∀ i : V, z.snd i = 0 ∨ z.snd i = 1) ∧
      ∃ C : Finset V, IsMaximalCommonClique 𝒰 (C : Set V) ∧ z.fst = charVec C) ∧
    (IsLocalMinOn (objG 𝒰 h𝒰 β γ) (deltaZero V 𝒰 ε) z →
      ∀ᶠ w in 𝓝[deltaZero V 𝒰 ε \ {z}] z, objG 𝒰 h𝒰 β γ z < objG 𝒰 h𝒰 β γ w) := by
  obtain ⟨hz_feas, hz_supp, hz_cl⟩ := mem_deltaZero_iff.1 hz
  have hx_simp := (mem_feasibleDomain_iff.1 hz_feas).1
  have hfwd : IsLocalMinOn (objG 𝒰 h𝒰 β γ) (deltaZero V 𝒰 ε) z → ∃ C : Finset V,
      IsMaximalCommonClique 𝒰 (C : Set V) ∧ z.fst = charVec C ∧ z.snd = indicatorVec C := by
    intro hloc; obtain ⟨C, hsubC, hCmax⟩ := exists_isMaximalCommonClique_of_isCommonClique hz_cl
    have hC_ne : C.Nonempty := (hz_supp ▸ supp_nonempty_of_mem_stdSimplex hx_simp).mono hsubC
    have hz_eq := ((prop1_a h𝒰 β hεle hγ (isMaximalCommonClique_iff.1 hCmax).1 hC_ne).2.2
      z (mem_faceSet_iff.2 ⟨hz_feas, hz_supp, hsubC⟩)).1 (hloc.mono fun w hw ↦
        mem_deltaZero_iff.2 ⟨(mem_faceSet_iff.1 hw).1, (mem_faceSet_iff.1 hw).2.1,
          (isMaximalCommonClique_iff.1 hCmax).1.subset (mem_faceSet_iff.1 hw).2.2⟩)
    exact ⟨C, hCmax, congr_arg WithLp.fst hz_eq, congr_arg WithLp.snd hz_eq⟩
  have hstr : (∃ C : Finset V, IsMaximalCommonClique 𝒰 (C : Set V) ∧
        z.fst = charVec C ∧ z.snd = indicatorVec C) →
      ∀ᶠ w in 𝓝[deltaZero V 𝒰 ε \ {z}] z, objG 𝒰 h𝒰 β γ z < objG 𝒰 h𝒰 β γ w := by
    rintro ⟨C, hCmax, hzx, hzy⟩; have hC_ne : C.Nonempty := by
      rw [← supp_charVec C, ← hzx]; exact supp_nonempty_of_mem_stdSimplex hx_simp
    have hz_eq : z = WithLp.toLp 2 (charVec C, indicatorVec C) :=
      WithLp.ofLp_injective 2 (Prod.ext hzx hzy)
    rw [hz_eq]; exact strict_localMin_of_isMaximalCommonClique h𝒰 β hεpos hεle hγ hCmax hC_ne
  have hiff1 : IsLocalMinOn (objG 𝒰 h𝒰 β γ) (deltaZero V 𝒰 ε) z ↔ ∃ C : Finset V,
      IsMaximalCommonClique 𝒰 (C : Set V) ∧ z.fst = charVec C ∧ z.snd = indicatorVec C := by
    refine ⟨hfwd, fun hex ↦ ?_⟩; rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    filter_upwards [eventually_nhdsWithin_iff.1 (hstr hex)] with w hw hw_d0
    rcases eq_or_ne w z with rfl | hne <;> [exact le_rfl; exact (hw ⟨hw_d0, hne⟩).le]
  exact ⟨hiff1, hiff1.trans ⟨fun ⟨C, hCmax, hzx, hzy⟩ ↦ ⟨fun i ↦ hzy ▸ indicatorVec_bin C i, C,
    hCmax, hzx⟩, fun ⟨hy01, C, hCmax, hzx⟩ ↦ ⟨C, hCmax, hzx, eq_indicatorVec_of_binary_of_supp_eq
      hy01 (by rw [← hz_supp, hzx, supp_charVec])⟩⟩, fun hloc ↦ hstr (hfwd hloc)⟩
end DeltaZeroLocalMin

/-! ### 2. Common-Clique Cardinality Monotonicity and Global Optimality on the Clique Union -/
section DeltaZeroGlobalMin
variable {V : Type*} [Fintype V]
private lemma objG_charVec_supp_le_of_mem_deltaZero {𝒰 : Finset (SimpleGraph V)}
    (h𝒰 : 𝒰.Nonempty) (β : ℝ) {γ ε : ℝ} (hεle : ε ≤ 1 / (Fintype.card V : ℝ)) (hγ : 0 < γ)
    {w : StateVec V} (hw : w ∈ deltaZero V 𝒰 ε) :
    objG 𝒰 h𝒰 β γ (WithLp.toLp 2 (charVec (supp w.snd), indicatorVec (supp w.snd))) ≤
      objG 𝒰 h𝒰 β γ w := by
  obtain ⟨hw_feas, hw_supp, hw_cl⟩ := mem_deltaZero_iff.1 hw; have hS_ne : (supp w.snd).Nonempty :=
    by rw [← hw_supp]; exact supp_nonempty_of_mem_stdSimplex (mem_feasibleDomain_iff.1 hw_feas).1
  rcases eq_or_ne w (WithLp.toLp 2 (charVec (supp w.snd), indicatorVec (supp w.snd))) with h | h
  exacts [(congr_arg (objG 𝒰 h𝒰 β γ) h.symm).le, ((prop1_a h𝒰 β hεle hγ hw_cl hS_ne).2.1 w
    (mem_faceSet_iff.2 ⟨hw_feas, hw_supp, Finset.Subset.rfl⟩) h).le]

/-- Order-reversing correspondence between `|C|` and `objG 𝒰 h𝒰 β γ (charVec C, y)`. -/
theorem maximum_card_iff {𝒰 : Finset (SimpleGraph V)} (h𝒰 : 𝒰.Nonempty) (β : ℝ) {γ : ℝ}
    (hγ : 0 < γ) {C₁ C₂ : Finset V} (hC₁ : IsCommonClique 𝒰 (C₁ : Set V))
    (hC₂ : IsCommonClique 𝒰 (C₂ : Set V)) (hC₁_ne : C₁.Nonempty) (hC₂_ne : C₂.Nonempty)
    {y₁ y₂ : EuclideanSpace ℝ V} (hy₁ : ∀ i : V, y₁ i = 0 ∨ y₁ i = 1) (hsupp₁ : supp y₁ = C₁)
    (hy₂ : ∀ i : V, y₂ i = 0 ∨ y₂ i = 1) (hsupp₂ : supp y₂ = C₂) :
    C₁.card ≤ C₂.card ↔ objG 𝒰 h𝒰 β γ (WithLp.toLp 2 (charVec C₂, y₂)) ≤
      objG 𝒰 h𝒰 β γ (WithLp.toLp 2 (charVec C₁, y₁)) := by
  rw [eq_indicatorVec_of_binary_of_supp_eq hy₁ hsupp₁,
    eq_indicatorVec_of_binary_of_supp_eq hy₂ hsupp₂,
    objG_charVec_indicatorVec_eq h𝒰 β γ (ε := 0) (by positivity) hC₁ hC₁_ne,
    objG_charVec_indicatorVec_eq h𝒰 β γ (ε := 0) (by positivity) hC₂ hC₂_ne]
  have hc₁ : (0 : ℝ) < C₁.card := Nat.cast_pos.2 hC₁_ne.card_pos
  have hc₂ : (0 : ℝ) < C₂.card := Nat.cast_pos.2 hC₂_ne.card_pos
  have hpos : 0 < 1 / (2 * (C₁.card : ℝ) * (C₂.card : ℝ)) + 1 / (2 * γ) := by positivity
  have hdiff : (1 / (2 * (C₁.card : ℝ)) - 1 - (1 / (2 * γ)) * (C₁.card : ℝ)) -
      (1 / (2 * (C₂.card : ℝ)) - 1 - (1 / (2 * γ)) * (C₂.card : ℝ)) = ((C₂.card : ℝ) -
      (C₁.card : ℝ)) * (1 / (2 * (C₁.card : ℝ) * (C₂.card : ℝ)) + 1 / (2 * γ)) := by
    field_simp [hc₁.ne', hc₂.ne', hγ.ne']; ring
  refine ⟨fun hle ↦ by linarith [mul_nonneg (sub_nonneg.2
    (by exact_mod_cast hle : (C₁.card : ℝ) ≤ C₂.card)) hpos.le], fun hle ↦ ?_⟩
  exact_mod_cast sub_nonneg.1 (nonneg_of_mul_nonneg_left
    (by linarith : 0 ≤ ((C₂.card : ℝ) - (C₁.card : ℝ)) * _) hpos)

/-- Characterization of global minimizers of `objG` on `deltaZero V 𝒰 ε` via maximum common
cliques. -/
theorem maximum_globalMin_iff {𝒰 : Finset (SimpleGraph V)} (h𝒰 : 𝒰.Nonempty) (β : ℝ) {γ ε : ℝ}
    (hεpos : 0 < ε) (hεle : ε ≤ 1 / (Fintype.card V : ℝ)) (hγ : 0 < γ) {z : StateVec V}
    (hz : z ∈ deltaZero V 𝒰 ε) :
    (IsMinOn (objG 𝒰 h𝒰 β γ) (deltaZero V 𝒰 ε) z ↔ (∀ i : V, z.snd i = 0 ∨ z.snd i = 1) ∧
      ∃ C : Finset V, IsMaximumCommonClique 𝒰 C ∧ z.fst = charVec C) ∧
    (IsMinOn (objG 𝒰 h𝒰 β γ) (deltaZero V 𝒰 ε) z ↔ ∃ C : Finset V,
      IsMaximumCommonClique 𝒰 C ∧ z = WithLp.toLp 2 (charVec C, indicatorVec C)) := by
  have hz_d0 := mem_deltaZero_iff.1 hz
  have hiff2 : IsMinOn (objG 𝒰 h𝒰 β γ) (deltaZero V 𝒰 ε) z ↔ ∃ C : Finset V,
      IsMaximumCommonClique 𝒰 C ∧ z = WithLp.toLp 2 (charVec C, indicatorVec C) := by
    refine ⟨fun hmin ↦ ?_, fun ⟨C, hC, hzeq⟩ w hw ↦ ?_⟩
    · obtain ⟨C, hCmax, hzx, hzy⟩ :=
        (prop2 h𝒰 β hεpos hεle hγ hz).1.1 (eventually_nhdsWithin_of_forall hmin)
      have hC_ne : C.Nonempty := by
        rw [← supp_charVec C, ← hzx]
        exact supp_nonempty_of_mem_stdSimplex (mem_feasibleDomain_iff.1 hz_d0.1).1
      have hz_eq : z = WithLp.toLp 2 (charVec C, indicatorVec C) :=
        WithLp.ofLp_injective 2 (Prod.ext hzx hzy)
      refine ⟨C, ⟨(isMaximalCommonClique_iff.1 hCmax).1, fun D hD ↦ ?_⟩, hz_eq⟩
      rcases D.eq_empty_or_nonempty with rfl | hD_ne; · simp
      have hle : objG 𝒰 h𝒰 β γ z ≤ objG 𝒰 h𝒰 β γ (WithLp.toLp 2 (charVec D, indicatorVec D)) :=
        hmin (charVec_indicatorVec_mem_deltaZero hεle hD hD_ne); rw [hz_eq] at hle
      exact (maximum_card_iff h𝒰 β hγ hD (isMaximalCommonClique_iff.1 hCmax).1 hD_ne hC_ne
        (indicatorVec_bin D) (supp_indicatorVec D) (indicatorVec_bin C) (supp_indicatorVec C)).2 hle
    · subst hzeq; obtain ⟨hw_feas, hw_supp, hw_cl⟩ := mem_deltaZero_iff.1 hw
      have hC_ne : C.Nonempty := by
        have hs := (mem_feasibleDomain_iff.1 hz_d0.1).1; change charVec C ∈ _ at hs
        simpa [supp_charVec] using supp_nonempty_of_mem_stdSimplex hs
      have hS_ne : (supp w.snd).Nonempty := by
        rw [← hw_supp]; exact supp_nonempty_of_mem_stdSimplex (mem_feasibleDomain_iff.1 hw_feas).1
      exact ((maximum_card_iff h𝒰 β hγ hw_cl hC.isCommonClique hS_ne hC_ne (indicatorVec_bin _)
        (supp_indicatorVec _) (indicatorVec_bin C) (supp_indicatorVec C)).1
        (hC.maximum (supp w.snd) hw_cl)).trans
        (objG_charVec_supp_le_of_mem_deltaZero h𝒰 β hεle hγ hw)
  exact ⟨hiff2.trans ⟨fun ⟨C, hC, hzeq⟩ ↦ ⟨fun i ↦ by rw [hzeq]; exact indicatorVec_bin C i,
      C, hC, congr_arg WithLp.fst hzeq⟩, fun ⟨hy01, C, hC, hzx⟩ ↦ by
    have hzy : z.snd = indicatorVec C := eq_indicatorVec_of_binary_of_supp_eq hy01
      (by rw [← hz_d0.2.1, hzx, supp_charVec])
    exact ⟨C, hC, WithLp.ofLp_injective 2 (Prod.ext hzx hzy)⟩⟩, hiff2⟩
end DeltaZeroGlobalMin

/-! ### 3. Binary-Restricted Exact Penalization -/
section IntRestricted
/-- Binary-restricted feasible domain `{(x, y) ∈ feasibleDomain V ε | y ∈ {0, 1}^V}`. -/
def intFeasibleDomain (V : Type*) [Fintype V] (ε : ℝ) : Set (StateVec V) :=
  {z ∈ feasibleDomain V ε | ∀ i : V, z.snd i = 0 ∨ z.snd i = 1}

/-- Exact penalty threshold `(1 - 1 / (2 * (n - 1)) + (1 / (2 * γ)) * n) * (1 / (2 * ε ^ 2))`. -/
noncomputable def penaltyThreshold (n : ℕ) (γ ε : ℝ) : ℝ :=
  (1 - 1 / (2 * ((n : ℝ) - 1)) + (1 / (2 * γ)) * (n : ℝ)) * (1 / (2 * ε ^ 2))

/-- Definitional unfolding of `penaltyThreshold`. -/
theorem penaltyThreshold_def (n : ℕ) (γ ε : ℝ) : penaltyThreshold n γ ε =
    (1 - 1 / (2 * ((n : ℝ) - 1)) + (1 / (2 * γ)) * (n : ℝ)) * (1 / (2 * ε ^ 2)) := by
  unfold penaltyThreshold; rfl
variable {V : Type*} [Fintype V]

/-- Definitional unfolding of `intFeasibleDomain`. -/
theorem intFeasibleDomain_def (ε : ℝ) : intFeasibleDomain V ε =
    {z ∈ feasibleDomain V ε | ∀ i : V, z.snd i = 0 ∨ z.snd i = 1} := by
  unfold intFeasibleDomain; rfl

/-- Membership characterization for `intFeasibleDomain V ε`. -/
@[simp, grind =] theorem mem_intFeasibleDomain_iff {ε : ℝ} {z : StateVec V} :
    z ∈ intFeasibleDomain V ε ↔ z ∈ feasibleDomain V ε ∧ ∀ i : V, z.snd i = 0 ∨ z.snd i = 1 := by
  rw [intFeasibleDomain_def, Set.mem_ofPred_eq]

omit [Fintype V] in private lemma exists_nonadj_of_not_isCommonClique
    {𝒰 : Finset (SimpleGraph V)} {S : Finset V} (hnot : ¬ IsCommonClique 𝒰 (S : Set V)) :
    ∃ G ∈ 𝒰, ∃ h ∈ S, ∃ k ∈ S, h ≠ k ∧ ¬ G.Adj h k := by
  rw [isCommonClique_iff] at hnot; push Not at hnot; obtain ⟨G, hG, hnot_cl⟩ := hnot
  unfold SimpleGraph.IsClique Set.Pairwise at hnot_cl; push Not at hnot_cl
  obtain ⟨h, hhS, k, hkS, hne, hnadj⟩ := hnot_cl; exact ⟨G, hG, h, hhS, k, hkS, hne, hnadj⟩
private lemma penaltyThreshold_pos {n : ℕ} (hn : 2 ≤ n) {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) :
    0 < penaltyThreshold n γ ε := by
  rw [penaltyThreshold_def]; have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 / (2 * ((n : ℝ) - 1)) ≤ 1 / 2 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  exact mul_pos (by linarith [show 0 < (1 / (2 * γ)) * (n : ℝ) by positivity]) (by positivity)
private lemma objG_lt_zero_of_mem_deltaZero {𝒰 : Finset (SimpleGraph V)} (h𝒰 : 𝒰.Nonempty)
    (β : ℝ) {γ ε : ℝ} (hγ : 0 < γ) {z : StateVec V} (hz : z ∈ deltaZero V 𝒰 ε) :
    objG 𝒰 h𝒰 β γ z < 0 := by
  rw [objG_eq_of_mem_deltaZero h𝒰 β γ hz]; obtain ⟨hx_nn, hx_sum⟩ :=
    Optimization.mem_stdSimplex_iff.1 (mem_feasibleDomain_iff.1 (mem_deltaZero_iff.1 hz).1).1
  have hx1 : ‖z.fst‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq]; refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq hx_sum
    change ‖z.fst i‖ ^ 2 ≤ z.fst i; rw [Real.norm_eq_abs, sq_abs, sq]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      ((Finset.single_le_sum (fun j _ ↦ hx_nn j) (Finset.mem_univ i)).trans_eq hx_sum) (hx_nn i)
  linarith [show 0 ≤ (1 / (2 * γ)) * ‖z.snd‖ ^ 2 by positivity]
private lemma objG_pos_of_nonadj_ge_eps (hn : 2 ≤ Fintype.card V)
    {𝒰 : Finset (SimpleGraph V)} (h𝒰 : 𝒰.Nonempty) {β γ ε : ℝ}
    (hεpos : 0 < ε) (hγ : 0 < γ) (hβ : penaltyThreshold (Fintype.card V) γ ε < β)
    {z : StateVec V} (hz : z ∈ feasibleDomain V ε) {Gtilde : SimpleGraph V} (hG : Gtilde ∈ 𝒰)
    {h k : V} (hne : h ≠ k) (hnadj : ¬ Gtilde.Adj h k) (hh : ε ≤ z.fst h) (hk : ε ≤ z.fst k) :
    0 < objG 𝒰 h𝒰 β γ z := by
  have hne_V : Nonempty V := Fintype.card_pos_iff.1 (by omega); let n : ℝ := (Fintype.card V : ℝ)
  have hn_ge2 : (2 : ℝ) ≤ n := (by dsimp only [n]; exact_mod_cast hn)
  have hz_d := mem_feasibleDomain_iff.1 hz
  have hcl_le : Gtilde.cliqueNum ≤ Fintype.card V - 1 := by
    obtain ⟨M, hM⟩ := SimpleGraph.maximumClique_exists (G := Gtilde)
    rw [← Gtilde.maximumClique_card_eq_cliqueNum M hM]; have hle_univ := Finset.card_le_univ M
    by_contra hgt; have hM_univ := Finset.eq_univ_of_card M (by omega)
    exact hnadj (hM.isClique (by simp [hM_univ]) (by simp [hM_univ]) hne)
  have hcl_pos : (0 : ℝ) < Gtilde.cliqueNum :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero Gtilde.cliqueNum_ne_zero_of_finite)
  have hcl_le_r : (Gtilde.cliqueNum : ℝ) ≤ n - 1 := by
    have h1 : (Gtilde.cliqueNum : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := by exact_mod_cast hcl_le
    rwa [Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one] at h1
  have hreg_le : quadForm (regAdj Gtilde) z.fst ≤ 1 - 1 / (2 * (n - 1)) := by
    linarith [quadForm_regAdj_le Gtilde hz_d.1, div_le_div_of_nonneg_left zero_le_one
      (by positivity : 0 < 2 * (Gtilde.cliqueNum : ℝ))
      (by linarith : 2 * (Gtilde.cliqueNum : ℝ) ≤ 2 * (n - 1))]
  have hβ_pos : 0 < β := (penaltyThreshold_pos hn hγ hεpos).trans hβ
  have hpen_ge : 2 * ε ^ 2 ≤ quadForm (denseRegAdj V - regAdj Gtilde) z.fst := by
    nlinarith [two_mul_le_quadForm_denseRegAdj_sub_regAdj
      (Optimization.mem_stdSimplex_iff.1 hz_d.1).1 hne hnadj]
  have hβ_mul : 1 - 1 / (2 * (n - 1)) + (1 / (2 * γ)) * n < 2 * β * ε ^ 2 := by
    have hmul := mul_lt_mul_of_pos_right hβ (by positivity : 0 < 2 * ε ^ 2)
    rw [penaltyThreshold_def] at hmul
    have hs : (1 - 1 / (2 * (n - 1)) + (1 / (2 * γ)) * n) * (1 / (2 * ε ^ 2)) * (2 * ε ^ 2) =
        1 - 1 / (2 * (n - 1)) + (1 / (2 * γ)) * n := by field_simp [hεpos.ne']
    dsimp only [n] at hs; linarith
  have hy_le : (1 / (2 * γ)) * ‖z.snd‖ ^ 2 ≤ (1 / (2 * γ)) * n := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity); rw [EuclideanSpace.norm_sq_eq]
    exact (Finset.sum_le_sum fun i _ ↦ (by rw [Real.norm_eq_abs, sq_abs]; nlinarith [hz_d.2.2 i] :
      ‖z.snd i‖ ^ 2 ≤ 1)).trans_eq (by simp [n])
  exact (show 0 < gU β γ Gtilde z by rw [gU_def, fU_def]; nlinarith).trans_le
    (gU_le_objG h𝒰 β γ hG z)
private lemma feasible_binary_maxClique_iff [Nonempty V] {𝒰 : Finset (SimpleGraph V)} {ε : ℝ}
    (hεpos : 0 < ε) (hεle : ε ≤ 1 / (Fintype.card V : ℝ)) {z : StateVec V} :
    (∃ C : Finset V, IsMaximumCommonClique 𝒰 C ∧ z = WithLp.toLp 2 (charVec C, indicatorVec C)) ↔
      (z ∈ feasibleDomain V ε ∧ (∀ i : V, z.snd i = 0 ∨ z.snd i = 1) ∧
        ∃ C : Finset V, IsMaximumCommonClique 𝒰 C ∧ z.fst = charVec C) :=
  ⟨fun ⟨C, hC, hzeq⟩ ↦ ⟨hzeq ▸ charVec_indicatorVec_mem_feasibleDomain hC.nonempty hεle,
     fun i ↦ by rw [hzeq]; exact indicatorVec_bin C i, C, hC, congr_arg WithLp.fst hzeq⟩,
   fun ⟨hz_feas, hy_bin, C, hC, hzx⟩ ↦ by
     have hzy : z.snd = indicatorVec C := eq_indicatorVec_of_binary_of_supp_eq hy_bin
       (by rw [← supp_fst_eq_supp_snd_of_mem_feasibleDomain hεpos hz_feas, hzx, supp_charVec])
     exact ⟨C, hC, WithLp.ofLp_injective 2 (Prod.ext hzx hzy)⟩⟩

/-- Exact equivalence between global minimizers of `objG` on `intFeasibleDomain V ε` and maximum
common cliques across `𝒰` above `penaltyThreshold`. -/
theorem th_intequiv (hn : 2 ≤ Fintype.card V) {𝒰 : Finset (SimpleGraph V)} (h𝒰 : 𝒰.Nonempty)
    {β γ ε : ℝ} (hεpos : 0 < ε) (hεle : ε ≤ 1 / (Fintype.card V : ℝ)) (hγ : 0 < γ)
    (hβ : penaltyThreshold (Fintype.card V) γ ε < β) {z : StateVec V} :
    ((z ∈ intFeasibleDomain V ε ∧ IsMinOn (objG 𝒰 h𝒰 β γ) (intFeasibleDomain V ε) z) ↔
      (z ∈ intFeasibleDomain V ε ∧ ∃ C : Finset V, IsMaximumCommonClique 𝒰 C ∧ z.fst = charVec C)) ∧
    ((z ∈ intFeasibleDomain V ε ∧ IsMinOn (objG 𝒰 h𝒰 β γ) (intFeasibleDomain V ε) z) ↔ ∃ C :
      Finset V, IsMaximumCommonClique 𝒰 C ∧ z = WithLp.toLp 2 (charVec C, indicatorVec C)) := by
  have hne_V : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hnot_d0_pos : ∀ {w : StateVec V}, w ∈ intFeasibleDomain V ε → w ∉ deltaZero V 𝒰 ε →
      0 < objG 𝒰 h𝒰 β γ w := fun {w} hw_int hw_not ↦ by
    obtain ⟨hw_feas, hw_bin⟩ := mem_intFeasibleDomain_iff.1 hw_int
    have hw_supp := supp_fst_eq_supp_snd_of_mem_feasibleDomain hεpos hw_feas
    obtain ⟨Gtilde, hG, h, hhS, k, hkS, hne, hnadj⟩ := exists_nonadj_of_not_isCommonClique
      fun hcl ↦ hw_not (mem_deltaZero_iff.2 ⟨hw_feas, hw_supp, hcl⟩)
    have hxh := ((mem_feasibleDomain_iff.1 hw_feas).2.1 h).1
    rw [(hw_bin h).resolve_left (mem_supp_iff.1 hhS), mul_one] at hxh
    have hxk := ((mem_feasibleDomain_iff.1 hw_feas).2.1 k).1
    rw [(hw_bin k).resolve_left (mem_supp_iff.1 hkS), mul_one] at hxk
    exact objG_pos_of_nonadj_ge_eps hn h𝒰 hεpos hγ hβ hw_feas hG hne hnadj hxh hxk
  have hiff2 : (z ∈ intFeasibleDomain V ε ∧ IsMinOn (objG 𝒰 h𝒰 β γ) (intFeasibleDomain V ε) z) ↔
      ∃ C : Finset V, IsMaximumCommonClique 𝒰 C ∧
        z = WithLp.toLp 2 (charVec C, indicatorVec C) := by
    refine ⟨fun ⟨hz_int, hmin⟩ ↦ ?_, fun ⟨C, hC, hzeq⟩ ↦ ?_⟩
    · have hz_d0 : z ∈ deltaZero V 𝒰 ε := by
        by_contra hz_not; obtain ⟨C₀, hC₀⟩ := exists_isMaximumCommonClique 𝒰
        have hz₀_int : WithLp.toLp 2 (charVec C₀, indicatorVec C₀) ∈ intFeasibleDomain V ε :=
          mem_intFeasibleDomain_iff.2
            ⟨charVec_indicatorVec_mem_feasibleDomain hC₀.nonempty hεle, indicatorVec_bin C₀⟩
        linarith [hnot_d0_pos hz_int hz_not, show objG 𝒰 h𝒰 β γ z ≤ _ from hmin hz₀_int,
          objG_lt_zero_of_mem_deltaZero h𝒰 β hγ
            (charVec_indicatorVec_mem_deltaZero hεle hC₀.isCommonClique hC₀.nonempty)]
      refine (maximum_globalMin_iff h𝒰 β hεpos hεle hγ hz_d0).2.1 fun w hw ↦ ?_
      obtain ⟨hw_feas, hw_supp, _⟩ := mem_deltaZero_iff.1 hw
      have hS_ne : (supp w.snd).Nonempty := by
        rw [← hw_supp]; exact supp_nonempty_of_mem_stdSimplex (mem_feasibleDomain_iff.1 hw_feas).1
      exact (show objG 𝒰 h𝒰 β γ z ≤ _ from hmin (mem_intFeasibleDomain_iff.2
        ⟨charVec_indicatorVec_mem_feasibleDomain hS_ne hεle, indicatorVec_bin _⟩)).trans
        (objG_charVec_supp_le_of_mem_deltaZero h𝒰 β hεle hγ hw)
    · subst hzeq
      have hz_d0 := charVec_indicatorVec_mem_deltaZero hεle hC.isCommonClique hC.nonempty
      have hmin_d0 := (maximum_globalMin_iff h𝒰 β hεpos hεle hγ hz_d0).2.2 ⟨C, hC, rfl⟩
      refine ⟨mem_intFeasibleDomain_iff.2 ⟨charVec_indicatorVec_mem_feasibleDomain hC.nonempty hεle,
        indicatorVec_bin C⟩, fun w hw_int ↦ ?_⟩; by_cases hw_d0 : w ∈ deltaZero V 𝒰 ε
      exacts [hmin_d0 hw_d0,
        (objG_lt_zero_of_mem_deltaZero h𝒰 β hγ hz_d0).le.trans (hnot_d0_pos hw_int hw_d0).le]
  exact ⟨hiff2.trans ((feasible_binary_maxClique_iff hεpos hεle).trans
    (by rw [mem_intFeasibleDomain_iff, and_assoc])), hiff2⟩
end IntRestricted

/-! ### 4. Continuous Exact Penalization and Stable Global Minimizers -/
section StableGlobalMin
variable {V : Type*} [Fintype V]
/-- Parametric stability predicate for global minimizers on `feasibleDomain V (ε - δ)`. -/
def IsStableGlobalMin (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (γ ε : ℝ)
    (βParam : ℝ → ℝ) (z : StateVec V) : Prop :=
  ∃ δBar > 0, 0 < ε - δBar ∧ ∀ δ ∈ Set.Icc (0 : ℝ) δBar, z ∈ feasibleDomain V (ε - δ) ∧
    IsMinOn (objG 𝒰 h𝒰 (βParam (ε - δ)) γ) (feasibleDomain V (ε - δ)) z

/-- Definitional unfolding of `IsStableGlobalMin`. -/
theorem isStableGlobalMin_def (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (γ ε : ℝ)
    (βParam : ℝ → ℝ) (z : StateVec V) : IsStableGlobalMin 𝒰 h𝒰 γ ε βParam z =
      (∃ δBar > 0, 0 < ε - δBar ∧ ∀ δ ∈ Set.Icc (0 : ℝ) δBar, z ∈ feasibleDomain V (ε - δ) ∧
        IsMinOn (objG 𝒰 h𝒰 (βParam (ε - δ)) γ) (feasibleDomain V (ε - δ)) z) := by
  unfold IsStableGlobalMin; rfl

/-- Equivalence characterization for `IsStableGlobalMin`. -/
@[simp, grind =] theorem isStableGlobalMin_iff {𝒰 : Finset (SimpleGraph V)} {h𝒰 : 𝒰.Nonempty}
    {γ ε : ℝ} {βParam : ℝ → ℝ} {z : StateVec V} : IsStableGlobalMin 𝒰 h𝒰 γ ε βParam z ↔
      ∃ δBar > 0, 0 < ε - δBar ∧ ∀ δ ∈ Set.Icc (0 : ℝ) δBar, z ∈ feasibleDomain V (ε - δ) ∧
        IsMinOn (objG 𝒰 h𝒰 (βParam (ε - δ)) γ) (feasibleDomain V (ε - δ)) z := by
  rw [isStableGlobalMin_def]

omit [Fintype V] in private lemma sq_sum_div_card_le_sum_sq {F : Finset V} (hF : F.Nonempty)
    (f : V → ℝ) : (∑ i ∈ F, f i) ^ 2 / (F.card : ℝ) ≤ ∑ i ∈ F, (f i) ^ 2 := by
  have hc : (0 : ℝ) < F.card := Nat.cast_pos.2 hF.card_pos; let μ := (∑ i ∈ F, f i) / (F.card : ℝ)
  have hid : ∑ i ∈ F, (f i - μ) ^ 2 = (∑ i ∈ F, (f i) ^ 2) - (∑ i ∈ F, f i) ^ 2 / (F.card : ℝ) := by
    simp_rw [show ∀ i, (f i - μ) ^ 2 = (f i) ^ 2 - 2 * μ * f i + μ ^ 2 from fun _ ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul]; dsimp only [μ]; field_simp [hc.ne']; ring
  linarith [Finset.sum_nonneg fun i (_ : i ∈ F) ↦ sq_nonneg (f i - μ)]
omit [Fintype V] in private lemma pen_lower_bound {n γ ε' β w q : ℝ} (hn : 2 ≤ n) (hγ : 0 < γ)
    (hε : 0 < ε') (hw : 0 < w) (hq : 2 * w ≤ q)
    (hβ : (1 - 1 / (2 * (n - 1)) + (1 / (2 * γ)) * n) * (1 / (2 * ε' ^ 2)) < 1 + β) :
    (1 - 1 / (2 * (n - 1)) + (1 / (2 * γ)) * n) * (w / ε' ^ 2) < (1 + β) * q := by
  have hc : 1 / (2 * (n - 1)) ≤ 1 / 2 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have h1b : 0 < 1 + β := lt_trans
    (mul_pos (by linarith [show 0 < (1 / (2 * γ)) * n by positivity]) (by positivity)) hβ
  have h3 : (1 - 1 / (2 * (n - 1)) + (1 / (2 * γ)) * n) * (1 / (2 * ε' ^ 2)) * (2 * w) =
      (1 - 1 / (2 * (n - 1)) + (1 / (2 * γ)) * n) * (w / ε' ^ 2) := by field_simp [hε.ne']
  linarith [mul_lt_mul_of_pos_right hβ (by positivity : 0 < 2 * w),
    mul_le_mul_of_nonneg_left hq h1b.le]
omit [Fintype V] in private lemma subcase_lt_algebra {n m d γ ε' β t S nx ny q : ℝ} (hn : 2 ≤ n)
    (hd : 1 ≤ d) (hdm : d + 1 ≤ m) (hγ : 0 < γ) (hε : 0 < ε') (hinv : n ≤ 1 / ε') (ht : 0 < t)
    (hS0 : 0 ≤ S) (hS : S ≤ (n - d) * t) (hnx : (1 - S) ^ 2 / d ≤ nx)
    (hny : ny ≤ d + (n - d) * (t / ε') ^ 2) (hq : 2 * t ^ 2 ≤ q)
    (hβ : (1 - 1 / (2 * (n - 1)) + (1 / (2 * γ)) * n) * (1 / (2 * ε' ^ 2)) < 1 + β) :
    1 / (2 * m) - 1 - (1 / (2 * γ)) * m ≤
      (1 / 2 : ℝ) * nx - 1 + (1 + β) * q - (1 / (2 * γ)) * ny := by
  have hnm1 : 0 < n - 1 := (by linarith); have hd0 : 0 < d := by linarith
  have hc1 : 1 / (2 * (n - 1)) ≤ 1 / 2 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have hpen := pen_lower_bound hn hγ hε (by positivity : 0 < t ^ 2) hq hβ; rw [← div_pow] at hpen
  have hy_part : (1 / (2 * γ)) * (ny - m) ≤ (1 / (2 * γ)) * n * (t / ε') ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (t / ε')] :
      ny - m ≤ n * (t / ε') ^ 2) (by positivity : 0 ≤ 1 / (2 * γ))]
  have ht_eps : n / (n - 1) * S ≤ t / ε' := by
    have h2 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hnm1).2 (by nlinarith : S ≤ t * (n - 1)))
      (by positivity : 0 ≤ n); have h3 : n * t ≤ t / ε' := by
      rw [div_eq_mul_one_div, mul_comm t]; exact mul_le_mul_of_nonneg_right hinv ht.le
    linarith [show n / (n - 1) * S = n * (S / (n - 1)) by ring]
  have hS2 : S ^ 2 ≤ (1 - 1 / (2 * (n - 1))) * (t / ε') ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht_eps 2)
      (by linarith : 0 ≤ 1 - 1 / (2 * (n - 1)))
    have hid : (1 - 1 / (2 * (n - 1))) * (n / (n - 1)) ^ 2 - 1 =
        (3 * (n - 1) ^ 2 - 1) / (2 * (n - 1) ^ 3) := by field_simp [hnm1.ne']; ring
    have hrat : 1 ≤ (1 - 1 / (2 * (n - 1))) * (n / (n - 1)) ^ 2 := by
      linarith [div_nonneg (by nlinarith : 0 ≤ 3 * (n - 1) ^ 2 - 1)
        (by positivity : (0 : ℝ) ≤ 2 * (n - 1) ^ 3)]
    nlinarith [sq_nonneg S]
  have hid2 : (1 / 2 : ℝ) * ((1 - S) ^ 2 / d) + S ^ 2 - 1 / (2 * d + 1) =
      ((2 * d + 1) * S - 1) ^ 2 / (2 * d * (2 * d + 1)) :=
    by field_simp [hd0.ne', (by positivity : 0 < 2 * d + 1).ne']; ring
  linarith [div_nonneg (sq_nonneg ((2 * d + 1) * S - 1))
      (by positivity : (0 : ℝ) ≤ 2 * d * (2 * d + 1)),
    div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < 2 * d + 1)
      (by linarith : 2 * d + 1 ≤ 2 * m)]
omit [Fintype V] in private lemma subcase_eq_common_algebra {n m γ ε' β t a S ny q : ℝ}
    (hn : 2 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n - 1) (hγ : 0 < γ) (hε : 0 < ε') (hinv : n ≤ 1 / ε')
    (ht : 0 < t) (hta : t < a) (hS0 : 0 < S) (hS : S ≤ (n - m) * t)
    (hny : ny ≤ m + (n - m) * (t / ε') ^ 2) (hq : 2 * a * t ≤ q)
    (hβ : (1 - 1 / (2 * (n - 1)) + (1 / (2 * γ)) * n) * (1 / (2 * ε' ^ 2)) < 1 + β) :
    n * a * S + (1 / (2 * γ)) * (ny - m) ≤ (1 + β) * q := by
  have hnm1 : 0 < n - 1 := (by linarith); have hnm : 0 < n - m := by linarith
  have ha : 0 < a := ht.trans hta; have hc1 : 1 / (2 * (n - 1)) ≤ 1 / 2 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have hpen := pen_lower_bound hn hγ hε (by positivity : 0 < a * t)
    (by linarith : 2 * (a * t) ≤ q) hβ; have ht2 : (t / ε') ^ 2 ≤ a * t / ε' ^ 2 := by
    rw [div_pow]; exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hy_part : (1 / (2 * γ)) * (ny - m) ≤ (1 / (2 * γ)) * n * (a * t / ε' ^ 2) := by
    have h1 : (n - m) * (t / ε') ^ 2 ≤ n * (t / ε') ^ 2 := by nlinarith [sq_nonneg (t / ε')]
    have h2 := mul_le_mul_of_nonneg_left ht2 (by positivity : 0 ≤ n)
    linarith [mul_le_mul_of_nonneg_left (by linarith : ny - m ≤ n * (a * t / ε' ^ 2))
      (by positivity : 0 ≤ 1 / (2 * γ))]
  have hn2 : n ^ 2 ≤ 1 / ε' ^ 2 :=
    by simpa [one_div_pow] using pow_le_pow_left₀ (by positivity) hinv 2
  have hSt : S / (n - 1) ≤ t := by
    have h2 := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left zero_le_one hnm (by linarith : n - m ≤ n - 1)) hS0.le
    linarith [(div_le_iff₀ hnm).2 (by linarith : S ≤ t * (n - m)),
      show S / (n - 1) = S * (1 / (n - 1)) by ring, show S / (n - m) = S * (1 / (n - m)) by ring]
  have hat : a * (S / (n - 1)) * n ^ 2 ≤ a * t / ε' ^ 2 := by
    have h3 := mul_le_mul (mul_le_mul_of_nonneg_left hSt ha.le) hn2 (by positivity) (by positivity)
    rwa [mul_one_div] at h3
  have hid : (1 - 1 / (2 * (n - 1))) * (n ^ 2 / (n - 1)) - n = n * (n - 2) / (2 * (n - 1) ^ 2) :=
    by field_simp [hnm1.ne']; ring
  have hpoly : n ≤ (1 - 1 / (2 * (n - 1))) * (n ^ 2 / (n - 1)) := by
    linarith [div_nonneg (mul_nonneg (by positivity : 0 ≤ n) (by linarith : 0 ≤ n - 2))
      (by positivity : (0 : ℝ) ≤ 2 * (n - 1) ^ 2)]
  have hmul := mul_le_mul_of_nonneg_left hat (by linarith : 0 ≤ 1 - 1 / (2 * (n - 1)))
  have h4 := mul_le_mul_of_nonneg_right hpoly (by positivity : 0 ≤ a * S)
  nlinarith [show (n ^ 2 / (n - 1)) * (a * S) = a * (S / (n - 1)) * n ^ 2 by ring]
omit [Fintype V] in private lemma subcase_eq_m2_norm_algebra {n m t a S nx : ℝ} (hm2 : 2 ≤ m)
    (hmn : m ≤ n - 1) (ht : 0 < t) (hta : t < a) (hS0 : 0 < S) (hS : S ≤ (n - m) * t)
    (hnx : a ^ 2 + (1 - S - a) ^ 2 / (m - 1) ≤ nx) :
    1 / (2 * m) ≤ (1 / 2 : ℝ) * nx + n * a * S := by
  have hm0 : 0 < m := (by linarith); have hmm1 : 0 < m - 1 := (by linarith); have ha := ht.trans hta
  have hSa : S ≤ (n - m) * a := hS.trans (mul_le_mul_of_nonneg_left hta.le (by linarith))
  have hnaS : 2 * a * S + S ^ 2 ≤ n * a * S := by
    nlinarith [mul_le_mul_of_nonneg_right hm2 (by positivity : 0 ≤ a * S),
      mul_le_mul_of_nonneg_right hSa hS0.le]
  have hid : (1 / 2 : ℝ) * (a + S) ^ 2 + (1 - S - a) ^ 2 / (2 * (m - 1)) - 1 / (2 * m) =
      (m * (a + S) - 1) ^ 2 / (2 * m * (m - 1)) := by field_simp [hm0.ne', hmm1.ne']; ring
  have hu_ge : 1 / (2 * m) ≤ (1 / 2 : ℝ) * (a + S) ^ 2 + (1 - S - a) ^ 2 / (2 * (m - 1)) := by
    linarith [div_nonneg (sq_nonneg (m * (a + S) - 1)) (by positivity : (0 : ℝ) ≤ 2 * m * (m - 1))]
  have hdiv2 : (1 - S - a) ^ 2 / (2 * (m - 1)) = (1 / 2 : ℝ) * ((1 - S - a) ^ 2 / (m - 1)) :=
    by field_simp [hmm1.ne']
  nlinarith [mul_pos ha hS0, sq_nonneg S]
private lemma exists_critical_level_clique (hn : 2 ≤ Fintype.card V)
    {𝒰 : Finset (SimpleGraph V)} {ε' : ℝ} (hεle : ε' ≤ 1 / (Fintype.card V : ℝ)) {z : StateVec V}
    (hz : z ∈ feasibleDomain V ε') (hnot_supp : ¬ IsCommonClique 𝒰 (supp z.fst : Set V))
    (hB_cl : IsCommonClique 𝒰 (↑(Finset.univ.filter fun i ↦ ε' ≤ z.fst i) : Set V)) :
    ∃ t : ℝ, 0 < t ∧ t < ε' ∧ ¬ IsCommonClique 𝒰 (↑(Finset.univ.filter fun i ↦ t ≤ z.fst i) :
      Set V) ∧ (Finset.univ.filter fun i ↦ t < z.fst i).Nonempty ∧ IsCommonClique 𝒰
      (↑(Finset.univ.filter fun i ↦ t < z.fst i) : Set V) ∧
      ∃ u₀ ∉ Finset.univ.filter fun i ↦ t < z.fst i, z.fst u₀ = t := by
  classical
  have hne_V : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨hx_nn, hx_sum⟩ := Optimization.mem_stdSimplex_iff.1 (mem_feasibleDomain_iff.1 hz).1
  let B : Finset V := Finset.univ.filter fun i ↦ ε' ≤ z.fst i; have hB_ne : B.Nonempty := by
    by_contra hB_emp; rw [Finset.not_nonempty_iff_eq_empty] at hB_emp
    have hlt_all : ∀ i ∈ (Finset.univ : Finset V), z.fst i < ε' := fun i _ ↦ not_le.1 fun hge ↦ by
      have : i ∈ B := Finset.mem_filter.2 ⟨Finset.mem_univ i, hge⟩; simp [hB_emp] at this
    have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hlt_all
    rw [hx_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_lt
    have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 (by omega)
    have hnε := mul_le_mul_of_nonneg_left hεle hn_pos.le
    rw [mul_one_div_cancel hn_pos.ne'] at hnε; linarith
  let lev : ℝ → Finset V := fun c ↦ Finset.univ.filter fun i ↦ c ≤ z.fst i
  let bad : Finset V := (supp z.fst).filter fun u ↦ ¬ IsCommonClique 𝒰 (lev (z.fst u) : Set V)
  have hbad_ne : bad.Nonempty := by
    obtain ⟨u_min, hu_mem, hu_min⟩ := (supp z.fst).exists_min_image (fun u ↦ z.fst u)
      (supp_nonempty_of_mem_stdSimplex (mem_feasibleDomain_iff.1 hz).1)
    have hu_pos : 0 < z.fst u_min := lt_of_le_of_ne (hx_nn u_min) (Ne.symm (mem_supp_iff.1 hu_mem))
    have hlev : lev (z.fst u_min) = supp z.fst := by
      ext i; simp only [lev, Finset.mem_filter, Finset.mem_univ, true_and, mem_supp_iff]
      exact ⟨fun hle ↦ (hu_pos.trans_le hle).ne', fun hne ↦ hu_min i (mem_supp_iff.2 hne)⟩
    exact ⟨u_min, Finset.mem_filter.2 ⟨hu_mem, by rwa [hlev]⟩⟩
  obtain ⟨u₀, hu₀_bad, hu₀_max⟩ := bad.exists_max_image (fun u ↦ z.fst u) hbad_ne
  obtain ⟨hu₀_supp, hLt_not⟩ := Finset.mem_filter.1 hu₀_bad; let t : ℝ := z.fst u₀
  have ht_pos : 0 < t := lt_of_le_of_ne (hx_nn u₀) (Ne.symm (mem_supp_iff.1 hu₀_supp))
  have ht_lt_eps : t < ε' := not_le.1 fun hge ↦ hLt_not (hB_cl.subset fun i hi ↦ by
    simp only [lev, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hi ⊢
    exact hge.trans hi)
  let D : Finset V := Finset.univ.filter fun i ↦ t < z.fst i
  have hD_ne : D.Nonempty := hB_ne.mono fun i hi ↦
    Finset.mem_filter.2 ⟨Finset.mem_univ i, ht_lt_eps.trans_le (Finset.mem_filter.1 hi).2⟩
  have hD_cl : IsCommonClique 𝒰 (D : Set V) := by
    obtain ⟨u₁, hu₁_D, hu₁_min⟩ := D.exists_min_image (fun u ↦ z.fst u) hD_ne
    have ht_lt : t < z.fst u₁ := (Finset.mem_filter.1 hu₁_D).2
    have hu₁_cl : IsCommonClique 𝒰 (lev (z.fst u₁) : Set V) := by
      by_contra hnot; exact (hu₀_max u₁ (Finset.mem_filter.2
        ⟨mem_supp_iff.2 (ht_pos.trans ht_lt).ne', hnot⟩)).not_gt ht_lt
    exact hu₁_cl.subset fun i hi ↦ Finset.mem_filter.2 ⟨Finset.mem_univ i, hu₁_min i hi⟩
  exact ⟨t, ht_pos, ht_lt_eps, hLt_not, hD_ne, hD_cl, u₀, by simp [t], rfl⟩
/-- Exact penalization on `feasibleDomain V ε'` above `penaltyThreshold`. -/
theorem isMinOn_feasibleDomain_of_isMaximumCommonClique (hn : 2 ≤ Fintype.card V)
    {𝒰 : Finset (SimpleGraph V)} (h𝒰 : 𝒰.Nonempty) {β γ ε' : ℝ} (hεpos : 0 < ε')
    (hεle : ε' ≤ 1 / (Fintype.card V : ℝ)) (hγ : 0 < γ)
    (hβ : penaltyThreshold (Fintype.card V) γ ε' < β) {C : Finset V}
    (hC : IsMaximumCommonClique 𝒰 C) :
    IsMinOn (objG 𝒰 h𝒰 β γ) (feasibleDomain V ε') (WithLp.toLp 2 (charVec C, indicatorVec C)) := by
  classical
  have hne_V : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  let zStar := WithLp.toLp 2 (charVec C, indicatorVec C)
  have hzStar_d0 := charVec_indicatorVec_mem_deltaZero hεle hC.isCommonClique hC.nonempty
  intro z hz; by_cases hz_d0 : z ∈ deltaZero V 𝒰 ε'
  · exact ((maximum_globalMin_iff h𝒰 β hεpos hεle hγ hzStar_d0).2.2 ⟨C, hC, rfl⟩) hz_d0
  let B := Finset.univ.filter fun i ↦ ε' ≤ z.fst i; by_cases hB_cl : IsCommonClique 𝒰 (B : Set V)
  · have hz_d := mem_feasibleDomain_iff.1 hz
    obtain ⟨hx_nn, hx_sum⟩ := Optimization.mem_stdSimplex_iff.1 hz_d.1
    have hnot_supp : ¬ IsCommonClique 𝒰 (supp z.fst : Set V) := fun hcl ↦ hz_d0 (mem_deltaZero_iff.2
      ⟨hz, supp_fst_eq_supp_snd_of_mem_feasibleDomain hεpos hz,
        supp_fst_eq_supp_snd_of_mem_feasibleDomain hεpos hz ▸ hcl⟩)
    obtain ⟨t, ht_pos, -, hLt_not, hD_ne, hD_cl, u₀, hu₀_notD, hu₀_eq⟩ :=
      exists_critical_level_clique hn hεle hz hnot_supp hB_cl
    let D := Finset.univ.filter fun i ↦ t < z.fst i; let n : ℕ := Fintype.card V
    let m : ℕ := commonCliqueNum 𝒰; have hm_pos : 1 ≤ m := commonCliqueNum_pos 𝒰
    have hd_le_m : D.card ≤ m := hD_cl.card_le_commonCliqueNum; have hm_le_nm1 : m ≤ n - 1 := by
      have := commonCliqueNum_le_card 𝒰; by_contra hgt
      have hC_univ := Finset.eq_univ_of_card C (by have := hC.card_eq_commonCliqueNum; omega)
      exact hnot_supp (hC.isCommonClique.subset (by simp [hC_univ]))
    have hcard_compl : ((Finset.univ \ D).card : ℝ) = (n : ℝ) - (D.card : ℝ) := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      exact Nat.cast_sub (Finset.card_le_univ D)
    have hy_bd : ‖z.snd‖ ^ 2 ≤ (D.card : ℝ) + ((n : ℝ) - (D.card : ℝ)) * (t / ε') ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_sdiff (Finset.subset_univ D)]
      have h1 : ∑ i ∈ D, ‖z.snd i‖ ^ 2 ≤ (D.card : ℝ) :=
        (Finset.sum_le_sum fun i _ ↦ (by rw [Real.norm_eq_abs, sq_abs]; nlinarith [hz_d.2.2 i] :
          ‖z.snd i‖ ^ 2 ≤ 1)).trans_eq (by simp)
      have h2 : ∑ w ∈ Finset.univ \ D, ‖z.snd w‖ ^ 2 ≤ ((n : ℝ) - (D.card : ℝ)) * (t / ε') ^ 2 := by
        refine (Finset.sum_le_sum fun w hw ↦ ?_).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul, hcard_compl]); rw [Real.norm_eq_abs, sq_abs]
        exact pow_le_pow_left₀ (hz_d.2.2 w).1 ((le_div_iff₀' hεpos).2
          ((hz_d.2.1 w).1.trans (not_lt.1 (by simpa [D] using (Finset.mem_sdiff.1 hw).2)))) 2
      linarith
    let S : ℝ := ∑ w ∈ Finset.univ \ D, z.fst w
    have hS_pos : 0 < S := (hu₀_eq ▸ ht_pos).trans_le (Finset.single_le_sum (fun w _ ↦ hx_nn w)
      (Finset.mem_sdiff.2 ⟨Finset.mem_univ u₀, hu₀_notD⟩))
    have hS_up : S ≤ ((n : ℝ) - (D.card : ℝ)) * t :=
      (Finset.sum_le_sum fun w hw ↦ (not_lt.1 (by simpa [D] using (Finset.mem_sdiff.1 hw).2) :
        z.fst w ≤ t)).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, hcard_compl])
    have hsum_D : ∑ i ∈ D, z.fst i = 1 - S := by
      have hsp := Finset.sum_sdiff (Finset.subset_univ D) (f := fun i ↦ z.fst i)
      rw [hx_sum] at hsp; dsimp only [S]; linarith
    have hnx_ge : ∑ i ∈ D, (z.fst i) ^ 2 ≤ ‖z.fst‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_sdiff (Finset.subset_univ D)]
      have h1 : ∑ i ∈ D, (z.fst i) ^ 2 = ∑ i ∈ D, ‖z.fst i‖ ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]
      linarith [Finset.sum_nonneg fun w (_ : w ∈ Finset.univ \ D) ↦ sq_nonneg ‖z.fst w‖]
    have hinv : (n : ℝ) ≤ 1 / ε' := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega); rw [le_div_iff₀ hεpos]
      have hm := mul_le_mul_of_nonneg_left hεle hn_pos.le
      rwa [show (n : ℝ) * (1 / (Fintype.card V : ℝ)) = 1 from mul_one_div_cancel hn_pos.ne'] at hm
    have hβ1 : (1 - 1 / (2 * ((n : ℝ) - 1)) + (1 / (2 * γ)) * (n : ℝ)) * (1 / (2 * ε' ^ 2)) <
        1 + β := by rw [← penaltyThreshold_def]; linarith
    have hzStar_val : objG 𝒰 h𝒰 β γ zStar = 1 / (2 * (m : ℝ)) - 1 - (1 / (2 * γ)) * (m : ℝ) := by
      rw [objG_charVec_indicatorVec_eq h𝒰 β γ hεle hC.isCommonClique hC.nonempty,
        hC.card_eq_commonCliqueNum]
    rcases lt_or_eq_of_le hd_le_m with hd_lt | hd_eq
    · obtain ⟨Gtilde, hG, h, hhL, k, hkL, hne, hnadj⟩ := exists_nonadj_of_not_isCommonClique hLt_not
      have hq : 2 * t ^ 2 ≤ quadForm (denseRegAdj V - regAdj Gtilde) z.fst := by
        nlinarith [two_mul_le_quadForm_denseRegAdj_sub_regAdj hx_nn hne hnadj,
          (Finset.mem_filter.1 hhL).2, (Finset.mem_filter.1 hkL).2]
      have hcs : (1 - S) ^ 2 / (D.card : ℝ) ≤ ‖z.fst‖ ^ 2 := by
        rw [← hsum_D]; exact (sq_sum_div_card_le_sum_sq hD_ne _).trans hnx_ge
      refine (show objG 𝒰 h𝒰 β γ zStar ≤ gU β γ Gtilde z from ?_).trans (gU_le_objG h𝒰 β γ hG z)
      rw [hzStar_val, gU_eq_of_mem_stdSimplex β γ Gtilde hz_d.1]
      exact subcase_lt_algebra (by exact_mod_cast hn) (by exact_mod_cast hD_ne.card_pos)
        (by exact_mod_cast Nat.add_one_le_iff.2 hd_lt) hγ hεpos hinv ht_pos hS_pos.le hS_up
        hcs hy_bd hq hβ1
    · have hnot_ins : ¬ IsCommonClique 𝒰 (↑(insert u₀ D) : Set V) := fun hins ↦ by
        have hle := hins.card_le_commonCliqueNum
        rw [Finset.card_insert_of_notMem hu₀_notD, hd_eq] at hle; omega
      have ⟨Gtilde, hG, v, hvD, hnadj⟩ : ∃ G ∈ 𝒰, ∃ v ∈ D, ¬ G.Adj v u₀ := by
        by_contra hall; push Not at hall
        refine hnot_ins (isCommonClique_iff.2 fun G hG x hx y hy hxy ↦ ?_)
        simp only [Finset.coe_insert, Set.mem_insert_iff, SetLike.mem_coe] at hx hy
        rcases hx with rfl | hxD <;> rcases hy with rfl | hyD
        exacts [absurd rfl hxy, (hall G hG y hyD).symm, hall G hG x hxD,
          (isCommonClique_iff.1 hD_cl) G hG hxD hyD hxy]
      let a : ℝ := z.fst v; have ht_lt_a : t < a := (Finset.mem_filter.1 hvD).2
      have hvu₀ : v ≠ u₀ := fun e ↦ hu₀_notD (by subst e; exact hvD)
      have hq : 2 * a * t ≤ quadForm (denseRegAdj V - regAdj Gtilde) z.fst := by
        have := two_mul_le_quadForm_denseRegAdj_sub_regAdj hx_nn hvu₀ hnadj; rwa [hu₀_eq] at this
      have hmn_r : (m : ℝ) ≤ (n : ℝ) - 1 := by
        have h1 : (m : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hm_le_nm1
        rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h1
      have hd_r : (D.card : ℝ) = (m : ℝ) := (by exact_mod_cast hd_eq); rw [hd_r] at hS_up hy_bd
      have hcommon := subcase_eq_common_algebra (by exact_mod_cast hn) (by exact_mod_cast hm_pos)
        hmn_r hγ hεpos hinv ht_pos ht_lt_a hS_pos hS_up hy_bd hq hβ1
      have hmain : 1 / (2 * (m : ℝ)) ≤ (1 / 2 : ℝ) * ‖z.fst‖ ^ 2 + (n : ℝ) * a * S := by
        rcases eq_or_lt_of_le hm_pos with hm1 | hm2
        · have hm1_r : (m : ℝ) = 1 := by exact_mod_cast hm1.symm
          obtain ⟨w₀, hw₀⟩ := Finset.card_eq_one.1 (hd_eq.trans hm1.symm)
          have hD_sing : D = {v} := by rw [hw₀, (Finset.mem_singleton.1 (hw₀ ▸ hvD) : v = w₀)]
          have ha_eq : a = 1 - S := by dsimp only [a]; rw [← hsum_D, hD_sing, Finset.sum_singleton]
          have hna_sq : a ^ 2 ≤ ‖z.fst‖ ^ 2 := by
            have : ∑ i ∈ D, (z.fst i) ^ 2 = a ^ 2 := by rw [hD_sing, Finset.sum_singleton]
            linarith
          have hS_le : S ≤ ((n : ℝ) - 1) * a := by
            rw [hm1_r] at hS_up
            exact hS_up.trans (mul_le_mul_of_nonneg_left ht_lt_a.le (by linarith))
          have hnaS1 : S ≤ (n : ℝ) * a * S := by
            linarith [mul_le_mul_of_nonneg_right (by linarith [ha_eq] : 1 ≤ (n : ℝ) * a) hS_pos.le]
          rw [hm1_r]; nlinarith [sq_nonneg S, ha_eq]
        · have hm2_r : (2 : ℝ) ≤ m := (by exact_mod_cast hm2); let D' : Finset V := D.erase v
          have hD'_card : (D'.card : ℝ) = (m : ℝ) - 1 := by
            rw [Finset.card_erase_of_mem hvD, hd_eq, Nat.cast_sub hm_pos, Nat.cast_one]
          have hcs' := sq_sum_div_card_le_sum_sq (Finset.card_pos.1 (Nat.cast_pos.1
            (by linarith : (0 : ℝ) < D'.card))) (fun i ↦ z.fst i)
          have hsp1 := Finset.sum_erase_add D (fun i ↦ z.fst i) hvD
          have hsp2 := Finset.sum_erase_add D (fun i ↦ (z.fst i) ^ 2) hvD
          rw [show ∑ i ∈ D', z.fst i = 1 - S - a by dsimp only [D', a] at hsp1 ⊢; linarith,
            hD'_card] at hcs'
          exact subcase_eq_m2_norm_algebra hm2_r hmn_r ht_pos ht_lt_a hS_pos hS_up
            (by dsimp only [D', a] at hsp2; linarith)
      exact (show objG 𝒰 h𝒰 β γ zStar ≤ gU β γ Gtilde z by
        rw [hzStar_val, gU_eq_of_mem_stdSimplex β γ Gtilde hz_d.1]; linarith).trans
        (gU_le_objG h𝒰 β γ hG z)
  · obtain ⟨Gtilde, hG, h, hhB, k, hkB, hne, hnadj⟩ := exists_nonadj_of_not_isCommonClique hB_cl
    exact (objG_lt_zero_of_mem_deltaZero h𝒰 β hγ hzStar_d0).le.trans
      (objG_pos_of_nonadj_ge_eps hn h𝒰 hεpos hγ hβ hz hG hne hnadj
        (Finset.mem_filter.1 hhB).2 (Finset.mem_filter.1 hkB).2).le

/-- Equivalence between stable global minimizers on `feasibleDomain V ε` and maximum common cliques
across `𝒰` when `βParam ε' > penaltyThreshold |V| γ ε'` on `(0, ε]`. -/
theorem equivstable (hn : 2 ≤ Fintype.card V) {𝒰 : Finset (SimpleGraph V)} (h𝒰 : 𝒰.Nonempty)
    {γ ε : ℝ} (hεpos : 0 < ε) (hεle : ε ≤ 1 / (Fintype.card V : ℝ)) (hγ : 0 < γ) {βParam : ℝ → ℝ}
    (hβ : ∀ ε' ∈ Set.Ioc (0 : ℝ) ε, penaltyThreshold (Fintype.card V) γ ε' < βParam ε')
    {z : StateVec V} : (IsStableGlobalMin 𝒰 h𝒰 γ ε βParam z ↔ z ∈ feasibleDomain V ε ∧
      (∀ i : V, z.snd i = 0 ∨ z.snd i = 1) ∧
        ∃ C : Finset V, IsMaximumCommonClique 𝒰 C ∧ z.fst = charVec C) ∧
    (IsStableGlobalMin 𝒰 h𝒰 γ ε βParam z ↔ ∃ C : Finset V,
      IsMaximumCommonClique 𝒰 C ∧ z = WithLp.toLp 2 (charVec C, indicatorVec C)) := by
  have hne_V : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hiff2 : IsStableGlobalMin 𝒰 h𝒰 γ ε βParam z ↔ ∃ C : Finset V,
      IsMaximumCommonClique 𝒰 C ∧ z = WithLp.toLp 2 (charVec C, indicatorVec C) := by
    refine ⟨fun hstab ↦ ?_, fun ⟨C, hC, hzeq⟩ ↦ ?_⟩
    · obtain ⟨δBar, hδ_pos, hεδ_pos, hall⟩ := isStableGlobalMin_iff.1 hstab
      obtain ⟨hz0, hmin0⟩ := hall 0 ⟨le_rfl, hδ_pos.le⟩; rw [sub_zero] at hz0 hmin0
      obtain ⟨hzδ, hminδ⟩ := hall δBar ⟨hδ_pos.le, le_rfl⟩; let ε_δ : ℝ := ε - δBar
      have hy_bin : ∀ i : V, z.snd i = 0 ∨ z.snd i = 1 := fun i ↦ by
        classical
        by_contra hfrac; push Not at hfrac
        have hz0_d := mem_feasibleDomain_iff.1 hz0; have hzδ_d := mem_feasibleDomain_iff.1 hzδ
        have hy_pos : 0 < z.snd i := lt_of_le_of_ne (hz0_d.2.2 i).1 hfrac.1.symm
        have hy_lt1 : z.snd i < 1 := lt_of_le_of_ne (hz0_d.2.2 i).2 hfrac.2
        have hy_lt_div : z.snd i < z.fst i / ε_δ := (lt_div_iff₀' hεδ_pos).2
          ((mul_lt_mul_of_pos_right (by dsimp only [ε_δ]; linarith) hy_pos).trans_le
            (hz0_d.2.1 i).1)
        let step : ℝ := min (1 - z.snd i) (z.fst i / ε_δ - z.snd i)
        have hstep_pos : 0 < step := lt_min (sub_pos.2 hy_lt1) (sub_pos.2 hy_lt_div)
        let y' : EuclideanSpace ℝ V :=
          WithLp.toLp 2 fun j ↦ if j = i then z.snd i + step else z.snd j
        let z' : StateVec V := WithLp.toLp 2 (z.fst, y')
        have hy'_i : y' i = z.snd i + step := by change (if i = i then _ else _) = _; simp
        have hy'_ne : ∀ j ≠ i, y' j = z.snd j := fun j hj ↦ by
          change (if j = i then _ else _) = _; simp [hj]
        have hz'_feas : z' ∈ feasibleDomain V ε_δ := by
          rw [mem_feasibleDomain_iff]; refine ⟨hzδ_d.1, fun j ↦ ?_, fun j ↦ ?_⟩
          · change ε_δ * y' j ≤ z.fst j ∧ z.fst j ≤ y' j; by_cases hj : j = i
            · subst hj; rw [hy'_i]; have := min_le_right (1 - z.snd j) (z.fst j / ε_δ - z.snd j)
              exact ⟨(le_div_iff₀' hεδ_pos).1 (by dsimp only [step]; linarith),
                by linarith [(hzδ_d.2.1 j).2]⟩
            · rw [hy'_ne j hj]; exact hzδ_d.2.1 j
          · change 0 ≤ y' j ∧ y' j ≤ 1; by_cases hj : j = i
            · subst hj; rw [hy'_i]; exact ⟨by positivity,
                by linarith [min_le_left (1 - z.snd j) (z.fst j / ε_δ - z.snd j)]⟩
            · rw [hy'_ne j hj]; exact hzδ_d.2.2 j
        have hnorm_gt : ‖z.snd‖ ^ 2 < ‖z'.snd‖ ^ 2 := by
          change ‖z.snd‖ ^ 2 < ‖y'‖ ^ 2; rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
            ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i),
            ← Finset.sum_erase_add Finset.univ (fun j ↦ ‖y' j‖ ^ 2) (Finset.mem_univ i)]
          have heq_er : ∑ j ∈ Finset.univ.erase i, ‖z.snd j‖ ^ 2 =
              ∑ j ∈ Finset.univ.erase i, ‖y' j‖ ^ 2 :=
            Finset.sum_congr rfl fun j hj ↦ by rw [hy'_ne j (Finset.mem_erase.1 hj).1]
          rw [hy'_i, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; nlinarith
        obtain ⟨Gt, hGt, hGt_eq⟩ := exists_mem_eq_objG h𝒰 (βParam ε_δ) γ z'
        have hfst : z'.fst = z.fst := rfl
        have hg_lt : gU (βParam ε_δ) γ Gt z' < gU (βParam ε_δ) γ Gt z := by
          rw [gU_def, gU_def, fU_def, fU_def, hfst]
          linarith [mul_lt_mul_of_pos_left hnorm_gt (by positivity : 0 < 1 / (2 * γ))]
        exact (hGt_eq ▸ hg_lt.trans_le (gU_le_objG h𝒰 (βParam ε_δ) γ hGt z)).not_ge (hminδ hz'_feas)
      exact (th_intequiv hn h𝒰 hεpos hεle hγ (hβ ε ⟨hεpos, le_rfl⟩)).2.1
        ⟨mem_intFeasibleDomain_iff.2 ⟨hz0, hy_bin⟩,
          fun w hw ↦ hmin0 (mem_intFeasibleDomain_iff.1 hw).1⟩
    · subst hzeq; refine isStableGlobalMin_iff.2 ⟨ε / 2, by linarith, by linarith, fun δ hδ ↦ ?_⟩
      obtain ⟨hδ0, hδ_le⟩ := Set.mem_Icc.1 hδ; have hε'_pos : 0 < ε - δ := by linarith
      have hε'_le : ε - δ ≤ 1 / (Fintype.card V : ℝ) := (by linarith : ε - δ ≤ ε).trans hεle
      exact ⟨charVec_indicatorVec_mem_feasibleDomain hC.nonempty hε'_le,
        isMinOn_feasibleDomain_of_isMaximumCommonClique hn h𝒰 hε'_pos hε'_le hγ
          (hβ (ε - δ) ⟨hε'_pos, by linarith⟩) hC⟩
  exact ⟨hiff2.trans (feasible_binary_maxClique_iff hεpos hεle), hiff2⟩

/-- Concrete non-vacuity witness on `Fin 3` with `commonCliqueNum 𝒰 = 2` at `ε = 1 / 3, γ = 1`. -/
theorem exists_stableGlobalMin_fin3 :
    ∃ (𝒰 : Finset (SimpleGraph (Fin 3))) (h𝒰 : 𝒰.Nonempty) (C : Finset (Fin 3)),
      commonCliqueNum 𝒰 = 2 ∧ IsMaximumCommonClique 𝒰 C ∧
        IsStableGlobalMin 𝒰 h𝒰 1 (1 / 3) (fun ε' ↦ penaltyThreshold 3 1 ε' + 1)
          (WithLp.toLp 2 (charVec C, indicatorVec C)) := by
  classical
  let g1 : SimpleGraph (Fin 3) := SimpleGraph.fromRel fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)
  let g2 : SimpleGraph (Fin 3) := SimpleGraph.fromRel fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2)
  let 𝒰 : Finset (SimpleGraph (Fin 3)) := {g1, g2}; have h𝒰 : 𝒰.Nonempty := by simp [𝒰]
  let C : Finset (Fin 3) := {0, 1}; have hC_cl : IsCommonClique 𝒰 (C : Set (Fin 3)) := by
    rw [isCommonClique_iff]; intro G hG u hu v hv huv
    simp only [𝒰, Finset.mem_insert, Finset.mem_singleton] at hG
    simp only [C, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hG with rfl | rfl <;> rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      simp_all [g1, g2, SimpleGraph.fromRel]
  have hC_max : IsMaximumCommonClique 𝒰 C := by
    refine ⟨hC_cl, fun D hD ↦ ?_⟩; rw [show C.card = 2 by decide]
    have hle3 : D.card ≤ 3 := by simpa using Finset.card_le_univ D
    by_contra hgt; have hD_univ := Finset.eq_univ_of_card D (by simpa using (by omega : D.card = 3))
    have hadj02 : g1.Adj 0 2 :=
      (isCommonClique_iff.1 hD) g1 (by simp [𝒰]) (by simp [hD_univ]) (by simp [hD_univ]) (by decide)
    simp [g1, SimpleGraph.fromRel] at hadj02
  refine ⟨𝒰, h𝒰, C, by rw [← hC_max.card_eq_commonCliqueNum]; decide, hC_max,
    (equivstable (by decide : 2 ≤ Fintype.card (Fin 3)) h𝒰 (by norm_num : (0 : ℝ) < 1 / 3)
      (by norm_num : (1 / 3 : ℝ) ≤ 1 / (Fintype.card (Fin 3) : ℝ)) (by norm_num : (0 : ℝ) < 1)
      (fun ε' _ ↦ ?_)).2.2 ⟨C, hC_max, rfl⟩⟩
  show penaltyThreshold (Fintype.card (Fin 3)) 1 ε' < penaltyThreshold 3 1 ε' + 1
  simp only [Fintype.card_fin]; linarith
end StableGlobalMin
end Papers.arxiv_2601_05644

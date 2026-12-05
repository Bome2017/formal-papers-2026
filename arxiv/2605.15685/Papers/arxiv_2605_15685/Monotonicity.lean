module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taiki Yamada, "Forman--Ricci Curvature on
   Contact-Sequence Temporal Networks via Spatiotemporal Prism Complexes", arXiv:2605.15685,
   https://arxiv.org/abs/2605.15685. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15685.PrismCoupling

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Monotonicity of Forman–Ricci Curvature for Persistent Simplices

Formalization of the vertex-order-compatible monotonicity theorem for
persistent spatial edges in the spatiotemporal prism complex, the explicit injection `prismPhi`
from prism-origin parallel edges into prism-origin `2`-cofaces, and the exact equality
characterization in terms of temporal edges, from Taiki Yamada, *Forman--Ricci Curvature on
Contact-Sequence Temporal Networks via Spatiotemporal Prism Complexes* (`arXiv:2605.15685`), under
standard Lean axioms.

## Main declarations

- `parallelPrism_mem_eq_temporal`.
- `prismPhi`, `prismPhi_def`, `prismPhi_left`, `prismPhi_right`.
- `card_parallelPrism_le_card_cof₂Prism`.
- `monotonicity_ge_zero`, `monotonicity_eq_zero_iff`.
- `prop_monotonicity`, `prop_monotonicity_of_ne`.

## Source correspondence

- `main.tex`:
  - Repaired monotonicity theorem and equality characterization:
    `parallelPrism_mem_eq_temporal`, `prismPhi`,
    `card_parallelPrism_le_card_cof₂Prism`, `monotonicity_ge_zero`, `monotonicity_eq_zero_iff`,
    `prop_monotonicity`, `prop_monotonicity_of_ne`.

## Formalization Notes

- In `main.tex`, the statement omits
  an order-compatibility hypothesis preventing a persistent simplex $\sigma \supseteq \{u, v\}$
  from containing an intermediate vertex $w_*$ strictly between $u$ and $v$ in the linear order on
  $V$ used by Hatcher's prism operator. Without this hypothesis, Hatcher's prism triangulation
  creates diagonal parallel edges yielding strictly negative curvature shift while satisfying both
  `(A1)` and `(A2)` (verified in `Papers.arxiv_2605_15685.MonotonicitySharpness`).
- In the proof of `\label{prop:monotonicity}`, the injection $\Phi$ is written as sending
  $\{(u, t_k), (w_*, t_{k+s_*})\}$ to $\{(u, t_k), (v, t_k), (w_*, t_{k+s_*})\}$; when $w_* = u$,
  that triangle would contain both $e^{(k)}$ and $\hat e$, contradicting parallelism. The
  repaired injection `prismPhi` sends $\{(u, t_k), (u, t')\} \mapsto \{(u, t_k), (v, t_k),
  (v, t')\}$ (for $t_k < t'$) and $\{(v, t'), (v, t_k)\} \mapsto \{(u, t'), (u, t_k), (v, t_k)\}$
  (for $t' < t_k$).
-/

public section

namespace Papers.arxiv_2605_15685

open PreAbstractSimplicialComplex ContactSequence

/-! ### Monotonicity for persistent simplices and equality characterization -/

section MonotonicityTheorem

variable {V : Type*} [LinearOrder V]

private lemma mem_spacetimeFlag_image {C : ContactSequence V} {t : ℝ} {σ : Finset V}
    (hσ : σ ∈ C.spatialFlagComplex t) :
    σ.image (fun x ↦ (x, t)) ∈ C.spacetimeFlagComplex t := by
  rw [mem_spacetimeFlagComplex_iff]
  refine ⟨?_, fun p hp ↦ by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp; rfl⟩
  have himg : (σ.image (fun x ↦ (x, t))).image Prod.fst = σ := by ext x; simp
  rwa [himg]

private lemma mem_prismStack_of_distinct_times {C : ContactSequence V} {K : ℕ}
    {τ : Finset (V × ℝ)} (hτ : τ ∈ C.spatiotemporalPrismComplex K)
    {p q : V × ℝ} (hp : p ∈ τ) (hq : q ∈ τ) (hpq : p.2 < q.2) :
    (p.2, q.2) ∈ C.activeTimePairs K ∧ τ ∈ C.prismStack p.2 q.2 := by
  rcases mem_spatiotemporalPrismComplex_iff.mp hτ with ⟨s, _, hτs⟩ | ⟨⟨s₁, s₂⟩, hs, hτp⟩
  · have hps := (mem_spacetimeFlagComplex_iff.mp hτs).2 p hp
    have hqs := (mem_spacetimeFlagComplex_iff.mp hτs).2 q hq
    exact absurd (hps.trans hqs.symm) hpq.ne
  · obtain ⟨σ, _, hτh⟩ := mem_prismStack_iff.mp hτp
    have hs_lt := C.lt_of_mem_activeTimePairs hs
    rcases snd_subset_pair_of_mem_hatcherPrism hτh hp with hp2 | hp2 <;>
      rcases snd_subset_pair_of_mem_hatcherPrism hτh hq with hq2 | hq2
    · exact absurd (hp2.trans hq2.symm) hpq.ne
    · rw [hp2, hq2]; exact ⟨hs, hτp⟩
    · rw [hp2, hq2] at hpq; exact absurd hs_lt (not_lt.mpr hpq.le)
    · exact absurd (hp2.trans hq2.symm) hpq.ne

private lemma fst_le_of_mem_hatcherPrism_pair {σ : Finset V} {s₁ s₂ : ℝ} (hs : s₁ < s₂)
    {τ : Finset (V × ℝ)} (hτ : τ ∈ hatcherPrism σ s₁ s₂) {p q : V × ℝ}
    (hp : p ∈ τ) (hq : q ∈ τ) (hp2 : p.2 = s₁) (hq2 : q.2 = s₂) : p.1 ≤ q.1 := by
  obtain ⟨-, k, _, hsub⟩ := mem_hatcherPrism_iff.mp hτ
  have hmem {r : V × ℝ} (hr : r ∈ τ) : (r.1 ≤ k ∧ r.2 = s₁) ∨ (k ≤ r.1 ∧ r.2 = s₂) := by
    rcases Finset.mem_union.mp (hsub hr) with h | h <;>
      obtain ⟨_, hv, hveq⟩ := Finset.mem_image.mp h <;> [left; right] <;>
      exact ⟨(congrArg Prod.fst hveq) ▸ (Finset.mem_filter.mp hv).2,
        (congrArg Prod.snd hveq).symm⟩
  exact ((hmem hp).elim (·.1) (fun h ↦ absurd (hp2.symm.trans h.2) hs.ne)).trans
    ((hmem hq).elim (fun h ↦ absurd (hq2.symm.trans h.2) hs.ne.symm) (·.1))

private lemma triple_mem_hatcherPrism_left {σ : Finset V} {u v w : V} {t t' : ℝ}
    (hu : u ∈ σ) (hv : v ∈ σ) (hw : w ∈ σ) (huv : u ≤ v) (hvw : v ≤ w) :
    ({(u, t), (v, t), (w, t')} : Finset (V × ℝ)) ∈ hatcherPrism σ t t' := by
  refine mem_hatcherPrism_iff.mpr ⟨Finset.insert_nonempty _ _, v, hv, fun p hp ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, huv⟩, rfl⟩)
  · exact Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, le_rfl⟩, rfl⟩)
  · exact Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hvw⟩, rfl⟩)

private lemma triple_mem_hatcherPrism_right {σ : Finset V} {w u v : V} {t' t : ℝ}
    (hw : w ∈ σ) (hu : u ∈ σ) (hv : v ∈ σ) (hwu : w ≤ u) (huv : u ≤ v) :
    ({(w, t'), (u, t), (v, t)} : Finset (V × ℝ)) ∈ hatcherPrism σ t' t := by
  refine mem_hatcherPrism_iff.mpr ⟨Finset.insert_nonempty _ _, u, hu, fun p hp ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hwu⟩, rfl⟩)
  · exact Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, le_rfl⟩, rfl⟩)
  · exact Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, huv⟩, rfl⟩)

private lemma singleton_mem_hatcherPrism_pair {σ : Finset V} {w : V} (hw : w ∈ σ) (s₁ s₂ : ℝ) :
    ({(w, s₁), (w, s₂)} : Finset (V × ℝ)) ∈ hatcherPrism σ s₁ s₂ := by
  refine mem_hatcherPrism_iff.mpr ⟨Finset.insert_nonempty _ _, w, hw, fun p hp ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, le_rfl⟩, rfl⟩)
  · exact Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, le_rfl⟩, rfl⟩)

private lemma image_pair_eq (u v : V) (t : ℝ) :
    ({u, v} : Finset V).image (fun x ↦ (x, t)) = {(u, t), (v, t)} := by simp

private lemma not_parallel_of_common_tri {C : ContactSequence V} {K : ℕ} {t_k : ℝ} {u v : V}
    (huv : u < v) {e' T : Finset (V × ℝ)}
    (hpar : IsParallel (C.spatiotemporalPrismComplex K)
      (({u, v} : Finset V).image (fun x ↦ (x, t_k))) e')
    (he_mem : ({u, v} : Finset V).image (fun x ↦ (x, t_k)) ∈ C.spatiotemporalPrismComplex K)
    (he'2 : e'.card = 2) (hTK : T ∈ C.spatiotemporalPrismComplex K) (hT3 : T.card = 3)
    (hut : (u, t_k) ∈ T) (hvt : (v, t_k) ∈ T) (he'T : e' ⊆ T) (hne_e' : T ≠ e') : False := by
  have hest2 : (({u, v} : Finset V).image (fun x ↦ (x, t_k))).card = 2 := by
    rw [image_pair_eq, Finset.card_pair (fun h ↦ huv.ne (congrArg Prod.fst h))]
  have hred := (isParallel_one_simplex_iff he_mem hpar.mem_right hest2 he'2 hpar.ne').mp hpar
  refine hred.2 ⟨T, hTK, hT3, ?_, Finset.ssubset_iff_subset_ne.mpr ⟨he'T, hne_e'.symm⟩⟩
  rw [image_pair_eq, Finset.ssubset_iff_subset_ne]
  refine ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · have := congrArg Finset.card heq
    rw [hT3, Finset.card_pair (fun h ↦ huv.ne (congrArg Prod.fst h))] at this
    omega

/-- Under `(A2)` and vertex-order compatibility for `u < v`, every prism-origin parallel edge
`e' ∈ parallelPrism C K t_k {u, v}` is a temporal edge, taking the form `{(u, t_k), (u, t')}`
with `(t_k, t') ∈ C.activeTimePairs K` or `{(v, t'), (v, t_k)}` with
`(t', t_k) ∈ C.activeTimePairs K`. -/
theorem parallelPrism_mem_eq_temporal {C : ContactSequence V} {K : ℕ} {t_k : ℝ} {u v : V}
    (huv : u < v) (he : ({u, v} : Finset V) ∈ C.spatialFlagComplex t_k)
    (hA2 : ∀ e' ∈ parallelPrism C K t_k {u, v},
      ∃ t' : ℝ, ((t_k, t') ∈ C.activeTimePairs K ∨ (t', t_k) ∈ C.activeTimePairs K) ∧
        ∃ σ ∈ C.spatialFlagComplex t_k ⊓ C.spatialFlagComplex t',
          ({u, v} : Finset V) ⊆ σ ∧
            (e' ∈ hatcherPrism σ t_k t' ∨ e' ∈ hatcherPrism σ t' t_k))
    (hOrd : ∀ t' : ℝ, ((t_k, t') ∈ C.activeTimePairs K ∨ (t', t_k) ∈ C.activeTimePairs K) →
      ∀ σ ∈ C.spatialFlagComplex t_k ⊓ C.spatialFlagComplex t',
        ({u, v} : Finset V) ⊆ σ → ∀ w ∈ σ, ¬ (u < w ∧ w < v))
    {e' : Finset (V × ℝ)} (he' : e' ∈ parallelPrism C K t_k {u, v}) :
    C.IsTemporalEdge K e' ∧
      ((∃ t' : ℝ, (t_k, t') ∈ C.activeTimePairs K ∧ e' = {(u, t_k), (u, t')}) ∨
        (∃ t' : ℝ, (t', t_k) ∈ C.activeTimePairs K ∧ e' = {(v, t'), (v, t_k)})) := by
  have hest_card : (({u, v} : Finset V).image (fun x ↦ (x, t_k))).card = 2 := by
    rw [image_pair_eq, Finset.card_pair (fun h ↦ huv.ne (congrArg Prod.fst h))]
  have hest_mem := C.spacetimeFlagComplex_le_spatiotemporalPrismComplex K t_k
    (mem_spacetimeFlag_image he)
  rw [mem_parallelPrism] at he'; obtain ⟨hpar, he'not⟩ := he'
  have he'2 : e'.card = 2 := by rw [← hpar.card_eq, hest_card]
  have hinter := card_inter_eq_one_of_isParallel hpar hest_card
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (({u, v} : Finset V).image
    (fun x ↦ (x, t_k)) ∩ e').card)
  rw [Finset.mem_inter] at hp
  have hp_est : p = (u, t_k) ∨ p = (v, t_k) := by
    have hp' := hp.1; rw [image_pair_eq] at hp'
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hp'
  have hsdiff_card : (e' \ {p}).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hp.2),
      Finset.card_singleton, he'2]
  obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hsdiff_card
  have hq_mem : q ∈ e' := (Finset.mem_sdiff.mp (hq_eq ▸ Finset.mem_singleton_self q)).1
  have he'_eq : e' = {p, q} := by
    ext r; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
    · intro hr
      by_cases hrp : r = p
      · exact Or.inl hrp
      · exact Or.inr (Finset.mem_singleton.mp (hq_eq ▸ Finset.mem_sdiff.mpr ⟨hr, by simp [hrp]⟩))
    · rintro (rfl | rfl)
      · exact hp.2
      · exact hq_mem
  have hq2_ne : q.2 ≠ t_k := fun hq2 ↦ he'not
    (mem_spacetimeFlagComplex_of_forall_snd_eq hpar.mem_right fun r hr ↦ by
      rw [he'_eq] at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · rcases hp_est with rfl | rfl <;> rfl
      · exact hq2)
  obtain ⟨t', ht'_pair, σ, hσ, heσ, he'_prism⟩ := hA2 e' (mem_parallelPrism.mpr ⟨hpar, he'not⟩)
  have hq2_eq : q.2 = t' := by
    have hq2_or : q.2 = t_k ∨ q.2 = t' := by
      rcases he'_prism with h | h
      · exact snd_subset_pair_of_mem_hatcherPrism h hq_mem
      · exact (snd_subset_pair_of_mem_hatcherPrism h hq_mem).symm
    exact hq2_or.resolve_left hq2_ne
  have hw_mem : q.1 ∈ σ := by
    rcases he'_prism with h | h <;>
      exact fst_image_subset_of_mem_hatcherPrism h (Finset.mem_image_of_mem _ hq_mem)
  have huσ : u ∈ σ := heσ (Finset.mem_insert_self u {v})
  have hvσ : v ∈ σ := heσ (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  have hnot_bet := hOrd t' ht'_pair σ hσ heσ q.1 hw_mem
  have hp2_eq : p.2 = t_k := by rcases hp_est with rfl | rfl <;> rfl
  have hq_sub : q = (q.1, t') := Prod.ext rfl hq2_eq
  have hq_ne_uv : (q.1, t') ≠ (u, t_k) ∧ (q.1, t') ≠ (v, t_k) :=
    ⟨fun h ↦ hq2_ne (hq2_eq.trans (congrArg Prod.snd h)),
     fun h ↦ hq2_ne (hq2_eq.trans (congrArg Prod.snd h))⟩
  have hmk_left (hvw : v ≤ q.1) (htk_lt : (t_k, t') ∈ C.activeTimePairs K)
      (hp_sub : p ∈ ({(u, t_k), (v, t_k), (q.1, t')} : Finset (V × ℝ))) : False := by
    have hTK := C.prismStack_le_spatiotemporalPrismComplex K htk_lt
      (mem_prismStack_iff.mpr ⟨σ, hσ, triple_mem_hatcherPrism_left huσ hvσ hw_mem huv.le hvw⟩)
    have hT3 : ({(u, t_k), (v, t_k), (q.1, t')} : Finset (V × ℝ)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [huv.ne, hq_ne_uv.1.symm]),
        Finset.card_pair hq_ne_uv.2.symm]
    refine not_parallel_of_common_tri huv hpar hest_mem he'2 hTK hT3 (by simp) (by simp) ?_
      (fun h ↦ by have := congrArg Finset.card h; rw [he'2, hT3] at this; omega)
    intro x hx; rw [he'_eq] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hp_sub
    · rw [Finset.mem_singleton.mp hx', hq_sub]; simp
  have hmk_right (hwu : q.1 ≤ u) (htk_gt : (t', t_k) ∈ C.activeTimePairs K)
      (hp_sub : p ∈ ({(q.1, t'), (u, t_k), (v, t_k)} : Finset (V × ℝ))) : False := by
    have hσ' : σ ∈ C.spatialFlagComplex t' ⊓ C.spatialFlagComplex t_k :=
      ⟨(mem_inf.mp hσ).2, (mem_inf.mp hσ).1⟩
    have hTK := C.prismStack_le_spatiotemporalPrismComplex K htk_gt
      (mem_prismStack_iff.mpr ⟨σ, hσ', triple_mem_hatcherPrism_right hw_mem huσ hvσ hwu huv.le⟩)
    have hT3 : ({(q.1, t'), (u, t_k), (v, t_k)} : Finset (V × ℝ)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hq_ne_uv.1, hq_ne_uv.2]),
        Finset.card_pair (fun h ↦ huv.ne (congrArg Prod.fst h))]
    refine not_parallel_of_common_tri huv hpar hest_mem he'2 hTK hT3 (by simp) (by simp) ?_
      (fun h ↦ by have := congrArg Finset.card h; rw [he'2, hT3] at this; omega)
    intro x hx; rw [he'_eq] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hp_sub
    · rw [Finset.mem_singleton.mp hx', hq_sub]; simp
  have hmain : (∃ t' : ℝ, (t_k, t') ∈ C.activeTimePairs K ∧ e' = {(u, t_k), (u, t')}) ∨
      (∃ t' : ℝ, (t', t_k) ∈ C.activeTimePairs K ∧ e' = {(v, t'), (v, t_k)}) := by
    rcases lt_or_gt_of_ne (hq2_eq ▸ hq2_ne).symm with hlt | hgt
    · have hpair : (t_k, t') ∈ C.activeTimePairs K :=
        ht'_pair.elim id (fun h ↦ absurd (C.lt_of_mem_activeTimePairs h) (not_lt.mpr hlt.le))
      have hst : C.prismStack t_k t' = C.prismStack p.2 q.2 := by rw [hp2_eq, hq2_eq]
      have hstack := (mem_prismStack_of_distinct_times hpar.mem_right hp.2 hq_mem
        (by rw [hp2_eq, hq2_eq]; exact hlt)).2
      rw [← hst] at hstack
      obtain ⟨σ', _, he'σ'⟩ := mem_prismStack_iff.mp hstack
      have hp_le_q := fst_le_of_mem_hatcherPrism_pair hlt he'σ' hp.2 hq_mem hp2_eq hq2_eq
      rcases hp_est with rfl | rfl
      · rcases lt_or_eq_of_le hp_le_q with hu_lt | hu_eq
        · have hv_le : v ≤ q.1 := by
            by_contra hltv; exact hnot_bet ⟨hu_lt, lt_of_not_ge hltv⟩
          exact absurd (hmk_left hv_le hpair (by simp)) False.elim
        · exact Or.inl ⟨t', hpair,
            by rw [he'_eq, show q = (u, t') from Prod.ext hu_eq.symm hq2_eq]⟩
      · exact absurd (hmk_left hp_le_q hpair (by simp)) False.elim
    · have hpair : (t', t_k) ∈ C.activeTimePairs K :=
        ht'_pair.elim (fun h ↦ absurd (C.lt_of_mem_activeTimePairs h) (not_lt.mpr hgt.le)) id
      have hst : C.prismStack t' t_k = C.prismStack q.2 p.2 := by rw [hp2_eq, hq2_eq]
      have hstack := (mem_prismStack_of_distinct_times hpar.mem_right hq_mem hp.2
        (by rw [hp2_eq, hq2_eq]; exact hgt)).2
      rw [← hst] at hstack
      obtain ⟨σ', _, he'σ'⟩ := mem_prismStack_iff.mp hstack
      have hq_le_p := fst_le_of_mem_hatcherPrism_pair hgt he'σ' hq_mem hp.2 hq2_eq hp2_eq
      rcases hp_est with rfl | rfl
      · exact absurd (hmk_right hq_le_p hpair (by simp)) False.elim
      · rcases lt_or_eq_of_le hq_le_p with hq_lt | hq_eq
        · have hq_le_u : q.1 ≤ u := by
            by_contra hltu; exact hnot_bet ⟨lt_of_not_ge hltu, hq_lt⟩
          exact absurd (hmk_right hq_le_u hpair (by simp)) False.elim
        · exact Or.inr ⟨t', hpair, by
            rw [he'_eq, show q = (v, t') from Prod.ext hq_eq hq2_eq, Finset.pair_comm]⟩
  refine ⟨?_, hmain⟩
  rcases hmain with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ <;>
    · have hlt := C.lt_of_mem_activeTimePairs hs
      rw [isTemporalEdge_def]
      refine ⟨hpar.mem_right, he'2, ?_, ?_⟩
      · rw [Finset.image_insert, Finset.image_singleton]; simp
      · rw [Finset.image_insert, Finset.image_singleton, Finset.card_pair hlt.ne]

/-- Explicit injection mapping prism-origin parallel edges of `{u, v}` at time `t_k` into
`cof₂Prism C K t_k {u, v}`: sending `{(u, t_k), (u, t')} ↦ {(u, t_k), (v, t_k), (v, t')}` and
`{(v, t'), (v, t_k)} ↦ {(u, t'), (u, t_k), (v, t_k)}`. -/
noncomputable def prismPhi (u v : V) (t_k : ℝ) (e' : Finset (V × ℝ)) : Finset (V × ℝ) :=
  if (u, t_k) ∈ e' then
    {(u, t_k), (v, t_k), (v, ∑ p ∈ e'.erase (u, t_k), p.2)}
  else
    {(u, ∑ p ∈ e'.erase (v, t_k), p.2), (u, t_k), (v, t_k)}

/-- Definitional equation for `prismPhi`. -/
lemma prismPhi_def (u v : V) (t_k : ℝ) (e' : Finset (V × ℝ)) :
    prismPhi u v t_k e' =
      if (u, t_k) ∈ e' then
        {(u, t_k), (v, t_k), (v, ∑ p ∈ e'.erase (u, t_k), p.2)}
      else
        {(u, ∑ p ∈ e'.erase (v, t_k), p.2), (u, t_k), (v, t_k)} :=
  (rfl)

/-- Evaluation of `prismPhi` on a forward temporal edge `{(u, t_k), (u, t')}`. -/
@[simp]
theorem prismPhi_left {u v : V} {t_k t' : ℝ} (ht : t_k ≠ t') :
    prismPhi u v t_k {(u, t_k), (u, t')} = {(u, t_k), (v, t_k), (v, t')} := by
  rw [prismPhi_def, ite_eq_left (by simp)]
  have hne : (u, t') ≠ (u, t_k) := fun h ↦ ht (congrArg Prod.snd h).symm
  have herase : ({(u, t_k), (u, t')} : Finset (V × ℝ)).erase (u, t_k) = {(u, t')} := by
    ext p; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ h2.resolve_left h1, fun h ↦ ⟨h ▸ hne, Or.inr h⟩⟩
  rw [herase, Finset.sum_singleton]

/-- Evaluation of `prismPhi` on a backward temporal edge `{(v, t'), (v, t_k)}`. -/
@[simp]
theorem prismPhi_right {u v : V} {t_k t' : ℝ} (huv : u ≠ v) (ht : t_k ≠ t') :
    prismPhi u v t_k {(v, t'), (v, t_k)} = {(u, t'), (u, t_k), (v, t_k)} := by
  rw [prismPhi_def, ite_eq_right (by simp [huv])]
  have hne : (v, t') ≠ (v, t_k) := fun h ↦ ht (congrArg Prod.snd h).symm
  have herase : ({(v, t'), (v, t_k)} : Finset (V × ℝ)).erase (v, t_k) = {(v, t')} := by
    ext p; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ h2.resolve_right h1, fun h ↦ ⟨h ▸ hne, Or.inl h⟩⟩
  rw [herase, Finset.sum_singleton]

private lemma prismPhi_mapsTo {C : ContactSequence V} {K : ℕ} {t_k : ℝ} {u v : V}
    (huv : u < v) (he : ({u, v} : Finset V) ∈ C.spatialFlagComplex t_k)
    (hA2 : ∀ e' ∈ parallelPrism C K t_k {u, v},
      ∃ t' : ℝ, ((t_k, t') ∈ C.activeTimePairs K ∨ (t', t_k) ∈ C.activeTimePairs K) ∧
        ∃ σ ∈ C.spatialFlagComplex t_k ⊓ C.spatialFlagComplex t',
          ({u, v} : Finset V) ⊆ σ ∧
            (e' ∈ hatcherPrism σ t_k t' ∨ e' ∈ hatcherPrism σ t' t_k))
    (hOrd : ∀ t' : ℝ, ((t_k, t') ∈ C.activeTimePairs K ∨ (t', t_k) ∈ C.activeTimePairs K) →
      ∀ σ ∈ C.spatialFlagComplex t_k ⊓ C.spatialFlagComplex t',
        ({u, v} : Finset V) ⊆ σ → ∀ w ∈ σ, ¬ (u < w ∧ w < v)) :
    Set.MapsTo (prismPhi u v t_k) (parallelPrism C K t_k {u, v})
      (cof₂Prism C K t_k {u, v}) := by
  intro e' he'
  obtain ⟨_, hform⟩ := parallelPrism_mem_eq_temporal huv he hA2 hOrd he'
  obtain ⟨t', _, σ, hσ, heσ, he'_pr⟩ := hA2 e' he'
  have huσ : u ∈ σ := heσ (Finset.mem_insert_self u {v})
  have hvσ : v ∈ σ := heσ (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  rcases hform with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
  · have hlt := C.lt_of_mem_activeTimePairs hs
    have hst : s = t' := by
      rcases he'_pr with h | h
      · exact (snd_subset_pair_of_mem_hatcherPrism h (by simp : (u, s) ∈ _)).resolve_left hlt.ne'
      · exact (snd_subset_pair_of_mem_hatcherPrism h (by simp : (u, s) ∈ _)).resolve_right hlt.ne'
    subst hst
    rw [Finset.mem_coe, prismPhi_left hlt.ne, mem_cof₂Prism]
    refine ⟨C.prismStack_le_spatiotemporalPrismComplex K hs
        (mem_prismStack_iff.mpr ⟨σ, hσ, triple_mem_hatcherPrism_left huσ hvσ hvσ huv.le le_rfl⟩),
      ?_, ?_, fun hm ↦ hlt.ne ((mem_spacetimeFlagComplex_iff.mp hm).2 (v, s) (by simp)).symm⟩
    · rw [image_pair_eq, Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx ↦ by simp at hx ⊢; tauto, fun heq ↦ ?_⟩
      have hm : (v, s) ∈ ({(u, t_k), (v, t_k)} : Finset (V × ℝ)) := by rw [heq]; simp
      simp [hlt.ne'] at hm
    · rw [Finset.card_insert_of_notMem (by simp [huv.ne]),
        Finset.card_pair (fun h ↦ hlt.ne (congrArg Prod.snd h))]
  · have hlt := C.lt_of_mem_activeTimePairs hs
    have hst : s = t' := by
      rcases he'_pr with h | h
      · exact (snd_subset_pair_of_mem_hatcherPrism h (by simp : (v, s) ∈ _)).resolve_left hlt.ne
      · exact (snd_subset_pair_of_mem_hatcherPrism h (by simp : (v, s) ∈ _)).resolve_right hlt.ne
    subst hst
    rw [Finset.mem_coe, prismPhi_right huv.ne hlt.ne', mem_cof₂Prism]
    have hσ' : σ ∈ C.spatialFlagComplex s ⊓ C.spatialFlagComplex t_k :=
      ⟨(mem_inf.mp hσ).2, (mem_inf.mp hσ).1⟩
    refine ⟨C.prismStack_le_spatiotemporalPrismComplex K hs
        (mem_prismStack_iff.mpr ⟨σ, hσ', triple_mem_hatcherPrism_right huσ huσ hvσ le_rfl huv.le⟩),
      ?_, ?_, fun hm ↦ hlt.ne ((mem_spacetimeFlagComplex_iff.mp hm).2 (u, s) (by simp))⟩
    · rw [image_pair_eq, Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx ↦ by simp at hx ⊢; tauto, fun heq ↦ ?_⟩
      have hm : (u, s) ∈ ({(u, t_k), (v, t_k)} : Finset (V × ℝ)) := by rw [heq]; simp
      simp [hlt.ne] at hm
    · rw [Finset.card_insert_of_notMem (by simp [hlt.ne]),
        Finset.card_pair (fun h ↦ huv.ne (congrArg Prod.fst h))]

private lemma prismPhi_injOn {C : ContactSequence V} {K : ℕ} {t_k : ℝ} {u v : V}
    (huv : u < v) (he : ({u, v} : Finset V) ∈ C.spatialFlagComplex t_k)
    (hA2 : ∀ e' ∈ parallelPrism C K t_k {u, v},
      ∃ t' : ℝ, ((t_k, t') ∈ C.activeTimePairs K ∨ (t', t_k) ∈ C.activeTimePairs K) ∧
        ∃ σ ∈ C.spatialFlagComplex t_k ⊓ C.spatialFlagComplex t',
          ({u, v} : Finset V) ⊆ σ ∧
            (e' ∈ hatcherPrism σ t_k t' ∨ e' ∈ hatcherPrism σ t' t_k))
    (hOrd : ∀ t' : ℝ, ((t_k, t') ∈ C.activeTimePairs K ∨ (t', t_k) ∈ C.activeTimePairs K) →
      ∀ σ ∈ C.spatialFlagComplex t_k ⊓ C.spatialFlagComplex t',
        ({u, v} : Finset V) ⊆ σ → ∀ w ∈ σ, ¬ (u < w ∧ w < v)) :
    Set.InjOn (prismPhi u v t_k) (parallelPrism C K t_k {u, v}) := by
  intro e₁ he₁ e₂ he₂ heq
  obtain ⟨_, hf₁⟩ := parallelPrism_mem_eq_temporal huv he hA2 hOrd he₁
  obtain ⟨_, hf₂⟩ := parallelPrism_mem_eq_temporal huv he hA2 hOrd he₂
  rcases hf₁ with ⟨t₁, ht₁, rfl⟩ | ⟨t₁, ht₁, rfl⟩ <;>
    rcases hf₂ with ⟨t₂, ht₂, rfl⟩ | ⟨t₂, ht₂, rfl⟩
  · have hlt₁ := C.lt_of_mem_activeTimePairs ht₁
    have hlt₂ := C.lt_of_mem_activeTimePairs ht₂
    rw [prismPhi_left hlt₁.ne, prismPhi_left hlt₂.ne] at heq
    have hm : (v, t₁) ∈ ({(u, t_k), (v, t_k), (v, t₂)} : Finset (V × ℝ)) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at hm
    rcases hm with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h3⟩
    · exact absurd h1.symm huv.ne
    · exact absurd h2.symm hlt₁.ne
    · rw [h3]
  · have hlt₁ := C.lt_of_mem_activeTimePairs ht₁
    have hlt₂ := C.lt_of_mem_activeTimePairs ht₂
    rw [prismPhi_left hlt₁.ne, prismPhi_right huv.ne hlt₂.ne'] at heq
    have hm : (v, t₁) ∈ ({(u, t₂), (u, t_k), (v, t_k)} : Finset (V × ℝ)) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at hm
    rcases hm with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
    · exact absurd h1.symm huv.ne
    · exact absurd h1.symm huv.ne
    · exact absurd h2.symm hlt₁.ne
  · have hlt₁ := C.lt_of_mem_activeTimePairs ht₁
    have hlt₂ := C.lt_of_mem_activeTimePairs ht₂
    rw [prismPhi_right huv.ne hlt₁.ne', prismPhi_left hlt₂.ne] at heq
    have hm : (u, t₁) ∈ ({(u, t_k), (v, t_k), (v, t₂)} : Finset (V × ℝ)) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at hm
    rcases hm with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact absurd h2 hlt₁.ne
    · exact absurd h1 huv.ne
    · exact absurd h1 huv.ne
  · have hlt₁ := C.lt_of_mem_activeTimePairs ht₁
    have hlt₂ := C.lt_of_mem_activeTimePairs ht₂
    rw [prismPhi_right huv.ne hlt₁.ne', prismPhi_right huv.ne hlt₂.ne'] at heq
    have hm : (u, t₁) ∈ ({(u, t₂), (u, t_k), (v, t_k)} : Finset (V × ℝ)) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at hm
    rcases hm with ⟨_, h3⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
    · rw [h3]
    · exact absurd h2 hlt₁.ne
    · exact absurd h1 huv.ne

/-- Under `(A2)` and order-compatibility, the prism-origin parallel set has cardinality at most
that of the prism-origin `2`-coface set. -/
theorem card_parallelPrism_le_card_cof₂Prism {C : ContactSequence V} {K : ℕ} {t_k : ℝ} {u v : V}
    (huv : u < v) (he : ({u, v} : Finset V) ∈ C.spatialFlagComplex t_k)
    (hA2 : ∀ e' ∈ parallelPrism C K t_k {u, v},
      ∃ t' : ℝ, ((t_k, t') ∈ C.activeTimePairs K ∨ (t', t_k) ∈ C.activeTimePairs K) ∧
        ∃ σ ∈ C.spatialFlagComplex t_k ⊓ C.spatialFlagComplex t',
          ({u, v} : Finset V) ⊆ σ ∧
            (e' ∈ hatcherPrism σ t_k t' ∨ e' ∈ hatcherPrism σ t' t_k))
    (hOrd : ∀ t' : ℝ, ((t_k, t') ∈ C.activeTimePairs K ∨ (t', t_k) ∈ C.activeTimePairs K) →
      ∀ σ ∈ C.spatialFlagComplex t_k ⊓ C.spatialFlagComplex t',
        ({u, v} : Finset V) ⊆ σ → ∀ w ∈ σ, ¬ (u < w ∧ w < v)) :
    (parallelPrism C K t_k {u, v}).card ≤ (cof₂Prism C K t_k {u, v}).card :=
  Finset.card_le_card_of_injOn (prismPhi u v t_k)
    (prismPhi_mapsTo huv he hA2 hOrd) (prismPhi_injOn huv he hA2 hOrd)

/-- Under `(A2)` and order-compatibility, the uniform-weight Forman–Ricci curvature shift of a
spatial edge `{u, v}` (`u < v`) from `C.spatialFlagComplex t_k` to `C.spatiotemporalPrismComplex K`
is nonnegative. -/
theorem monotonicity_ge_zero {C : ContactSequence V} {K : ℕ} {t_k : ℝ} {u v : V}
    (huv : u < v) (he : ({u, v} : Finset V) ∈ C.spatialFlagComplex t_k)
    (hA2 : ∀ e' ∈ parallelPrism C K t_k {u, v},
      ∃ t' : ℝ, ((t_k, t') ∈ C.activeTimePairs K ∨ (t', t_k) ∈ C.activeTimePairs K) ∧
        ∃ σ ∈ C.spatialFlagComplex t_k ⊓ C.spatialFlagComplex t',
          ({u, v} : Finset V) ⊆ σ ∧
            (e' ∈ hatcherPrism σ t_k t' ∨ e' ∈ hatcherPrism σ t' t_k))
    (hOrd : ∀ t' : ℝ, ((t_k, t') ∈ C.activeTimePairs K ∨ (t', t_k) ∈ C.activeTimePairs K) →
      ∀ σ ∈ C.spatialFlagComplex t_k ⊓ C.spatialFlagComplex t',
        ({u, v} : Finset V) ⊆ σ → ∀ w ∈ σ, ¬ (u < w ∧ w < v)) :
    0 ≤ formanCurvature (C.spatiotemporalPrismComplex K) (fun _ ↦ 1)
        (({u, v} : Finset V).image (fun x ↦ (x, t_k))) -
      formanCurvature (C.spatialFlagComplex t_k) (fun _ ↦ 1) {u, v} := by
  rw [formanCurvature_spatialEdge_sub_eq_card_sub C K he (Finset.card_pair huv.ne)]
  exact sub_nonneg.mpr (Nat.cast_le.mpr (card_parallelPrism_le_card_cof₂Prism huv he hA2 hOrd))

private lemma temporal_partner_left {C : ContactSequence V} {K : ℕ} {t_k s₁ : ℝ} {u v : V}
    (huv : u < v) (he_mem : ({u, v} : Finset V).image (fun x ↦ (x, t_k)) ∈
      C.spatiotemporalPrismComplex K)
    (hs : (s₁, t_k) ∈ C.activeTimePairs K) {σ : Finset V}
    (hσ : σ ∈ C.spatialFlagComplex s₁ ⊓ C.spatialFlagComplex t_k) (hvσ : v ∈ σ) :
    ({(v, s₁), (v, t_k)} : Finset (V × ℝ)) ∈ parallelPrism C K t_k {u, v} := by
  have hlt_s := C.lt_of_mem_activeTimePairs hs
  have hest_card : (({u, v} : Finset V).image (fun x ↦ (x, t_k))).card = 2 := by
    rw [image_pair_eq, Finset.card_pair (fun h ↦ huv.ne (congrArg Prod.fst h))]
  have he'_mem := C.prismStack_le_spatiotemporalPrismComplex K hs
    (mem_prismStack_iff.mpr ⟨σ, hσ, singleton_mem_hatcherPrism_pair hvσ s₁ t_k⟩)
  have he'_2 : ({(v, s₁), (v, t_k)} : Finset (V × ℝ)).card = 2 :=
    Finset.card_pair (fun h ↦ hlt_s.ne (congrArg Prod.snd h))
  have he'_not : ({(v, s₁), (v, t_k)} : Finset (V × ℝ)) ∉ C.spacetimeFlagComplex t_k :=
    fun hm ↦ hlt_s.ne ((mem_spacetimeFlagComplex_iff.mp hm).2 (v, s₁) (by simp))
  have he'_ne : ({u, v} : Finset V).image (fun x ↦ (x, t_k)) ≠ {(v, s₁), (v, t_k)} := by
    intro heq
    have hm : (v, s₁) ∈ ({(u, t_k), (v, t_k)} : Finset (V × ℝ)) := by
      rw [← image_pair_eq, heq]; simp
    simp [hlt_s.ne] at hm
  rw [mem_parallelPrism]
  refine ⟨(isParallel_one_simplex_iff he_mem he'_mem hest_card he'_2 he'_ne).mpr
      ⟨⟨(v, t_k), Finset.mem_inter.mpr ⟨by rw [image_pair_eq]; simp, by simp⟩⟩, ?_⟩, he'_not⟩
  rintro ⟨T', hT'K, _, heT', he'T'⟩
  have hvt' : (v, s₁) ∈ T' := he'T'.subset (by simp)
  have hutk : (u, t_k) ∈ T' := heT'.subset (Finset.mem_image_of_mem _ (by simp))
  obtain ⟨σ', _, hT'h⟩ := mem_prismStack_iff.mp
    (mem_prismStack_of_distinct_times hT'K hvt' hutk hlt_s).2
  exact absurd (fst_le_of_mem_hatcherPrism_pair hlt_s hT'h hvt' hutk rfl rfl) (not_le.mpr huv)

private lemma temporal_partner_right {C : ContactSequence V} {K : ℕ} {t_k s₂ : ℝ} {u v : V}
    (huv : u < v) (he_mem : ({u, v} : Finset V).image (fun x ↦ (x, t_k)) ∈
      C.spatiotemporalPrismComplex K)
    (hs : (t_k, s₂) ∈ C.activeTimePairs K) {σ : Finset V}
    (hσ : σ ∈ C.spatialFlagComplex t_k ⊓ C.spatialFlagComplex s₂) (huσ : u ∈ σ) :
    ({(u, t_k), (u, s₂)} : Finset (V × ℝ)) ∈ parallelPrism C K t_k {u, v} := by
  have hlt_s := C.lt_of_mem_activeTimePairs hs
  have hest_card : (({u, v} : Finset V).image (fun x ↦ (x, t_k))).card = 2 := by
    rw [image_pair_eq, Finset.card_pair (fun h ↦ huv.ne (congrArg Prod.fst h))]
  have he'_mem := C.prismStack_le_spatiotemporalPrismComplex K hs
    (mem_prismStack_iff.mpr ⟨σ, hσ, singleton_mem_hatcherPrism_pair huσ t_k s₂⟩)
  have he'_2 : ({(u, t_k), (u, s₂)} : Finset (V × ℝ)).card = 2 :=
    Finset.card_pair (fun h ↦ hlt_s.ne (congrArg Prod.snd h))
  have he'_not : ({(u, t_k), (u, s₂)} : Finset (V × ℝ)) ∉ C.spacetimeFlagComplex t_k :=
    fun hm ↦ hlt_s.ne' ((mem_spacetimeFlagComplex_iff.mp hm).2 (u, s₂) (by simp))
  have he'_ne : ({u, v} : Finset V).image (fun x ↦ (x, t_k)) ≠ {(u, t_k), (u, s₂)} := by
    intro heq
    have hm : (u, s₂) ∈ ({(u, t_k), (v, t_k)} : Finset (V × ℝ)) := by
      rw [← image_pair_eq, heq]; simp
    simp [hlt_s.ne'] at hm
  rw [mem_parallelPrism]
  refine ⟨(isParallel_one_simplex_iff he_mem he'_mem hest_card he'_2 he'_ne).mpr
      ⟨⟨(u, t_k), Finset.mem_inter.mpr ⟨by rw [image_pair_eq]; simp, by simp⟩⟩, ?_⟩, he'_not⟩
  rintro ⟨T', hT'K, _, heT', he'T'⟩
  have hut' : (u, s₂) ∈ T' := he'T'.subset (by simp)
  have hvtk : (v, t_k) ∈ T' := heT'.subset (Finset.mem_image_of_mem _ (by simp))
  obtain ⟨σ', _, hT'h⟩ := mem_prismStack_iff.mp
    (mem_prismStack_of_distinct_times hT'K hvtk hut' hlt_s).2
  exact absurd (fst_le_of_mem_hatcherPrism_pair hlt_s hT'h hvtk hut' rfl rfl) (not_le.mpr huv)

/-- Under `(A2)` and order-compatibility, the uniform-weight curvature shift vanishes if and only
if every `T ∈ cof₂Prism C K t_k {u, v}` contains a temporal edge as one of its `1`-faces. -/
theorem monotonicity_eq_zero_iff {C : ContactSequence V} {K : ℕ} {t_k : ℝ} {u v : V}
    (huv : u < v) (he : ({u, v} : Finset V) ∈ C.spatialFlagComplex t_k)
    (hA2 : ∀ e' ∈ parallelPrism C K t_k {u, v},
      ∃ t' : ℝ, ((t_k, t') ∈ C.activeTimePairs K ∨ (t', t_k) ∈ C.activeTimePairs K) ∧
        ∃ σ ∈ C.spatialFlagComplex t_k ⊓ C.spatialFlagComplex t',
          ({u, v} : Finset V) ⊆ σ ∧
            (e' ∈ hatcherPrism σ t_k t' ∨ e' ∈ hatcherPrism σ t' t_k))
    (hOrd : ∀ t' : ℝ, ((t_k, t') ∈ C.activeTimePairs K ∨ (t', t_k) ∈ C.activeTimePairs K) →
      ∀ σ ∈ C.spatialFlagComplex t_k ⊓ C.spatialFlagComplex t',
        ({u, v} : Finset V) ⊆ σ → ∀ w ∈ σ, ¬ (u < w ∧ w < v)) :
    formanCurvature (C.spatiotemporalPrismComplex K) (fun _ ↦ 1)
          (({u, v} : Finset V).image (fun x ↦ (x, t_k))) -
        formanCurvature (C.spatialFlagComplex t_k) (fun _ ↦ 1) {u, v} = 0 ↔
      ∀ T ∈ cof₂Prism C K t_k {u, v}, ∃ f ∈ T.powersetCard 2, C.IsTemporalEdge K f := by
  rw [formanCurvature_spatialEdge_sub_eq_card_sub C K he (Finset.card_pair huv.ne)]
  have hmaps := prismPhi_mapsTo huv he hA2 hOrd
  have hinj := prismPhi_injOn huv he hA2 hOrd
  have himg_sub : (parallelPrism C K t_k {u, v}).image (prismPhi u v t_k) ⊆
      cof₂Prism C K t_k {u, v} := fun T hT ↦ by
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hT; exact hmaps he'
  have himg_card : ((parallelPrism C K t_k {u, v}).image (prismPhi u v t_k)).card =
      (parallelPrism C K t_k {u, v}).card := Finset.card_image_of_injOn hinj
  constructor
  · intro hzero T hT
    have hcard_eq : (cof₂Prism C K t_k {u, v}).card = (parallelPrism C K t_k {u, v}).card :=
      Nat.cast_injective (sub_eq_zero.mp hzero)
    have himg_eq := Finset.eq_of_subset_of_card_le himg_sub (by rw [himg_card, hcard_eq])
    rw [← himg_eq, Finset.mem_image] at hT
    obtain ⟨e', he', rfl⟩ := hT
    obtain ⟨_, hform⟩ := parallelPrism_mem_eq_temporal huv he hA2 hOrd he'
    have hT_mem := hmaps he'; rw [Finset.mem_coe, mem_cof₂Prism] at hT_mem
    rcases hform with ⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩
    · have hlt := C.lt_of_mem_activeTimePairs ht'
      rw [prismPhi_left hlt.ne] at hT_mem ⊢
      refine ⟨{(v, t_k), (v, t')}, Finset.mem_powersetCard.mpr ⟨fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto,
        Finset.card_pair (fun h ↦ hlt.ne (congrArg Prod.snd h))⟩, ?_⟩
      rw [isTemporalEdge_def]
      refine ⟨((C.spatiotemporalPrismComplex K).isRelLowerSet_faces hT_mem.1).2 (fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
          (Finset.insert_nonempty _ _),
        Finset.card_pair (fun h ↦ hlt.ne (congrArg Prod.snd h)), ?_, ?_⟩
      · rw [Finset.image_insert, Finset.image_singleton]; simp
      · rw [Finset.image_insert, Finset.image_singleton, Finset.card_pair hlt.ne]
    · have hlt := C.lt_of_mem_activeTimePairs ht'
      rw [prismPhi_right huv.ne hlt.ne'] at hT_mem ⊢
      refine ⟨{(u, t'), (u, t_k)}, Finset.mem_powersetCard.mpr ⟨fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto,
        Finset.card_pair (fun h ↦ hlt.ne (congrArg Prod.snd h))⟩, ?_⟩
      rw [isTemporalEdge_def]
      refine ⟨((C.spatiotemporalPrismComplex K).isRelLowerSet_faces hT_mem.1).2 (fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
          (Finset.insert_nonempty _ _),
        Finset.card_pair (fun h ↦ hlt.ne (congrArg Prod.snd h)), ?_, ?_⟩
      · rw [Finset.image_insert, Finset.image_singleton]; simp
      · rw [Finset.image_insert, Finset.image_singleton, Finset.card_pair hlt.ne]
  · intro hall
    have heq_set : cof₂Prism C K t_k {u, v} =
        (parallelPrism C K t_k {u, v}).image (prismPhi u v t_k) := by
      refine Finset.Subset.antisymm (fun T hT ↦ ?_) himg_sub
      obtain ⟨f, hf, htemp⟩ := hall T hT
      rw [Finset.mem_powersetCard] at hf; rw [mem_cof₂Prism] at hT
      obtain ⟨hTK, heT, hT3, hTnot⟩ := hT
      obtain ⟨w, s₁, s₂, hs, _, _, rfl⟩ := isTemporalEdge_iff.mp htemp
      have hlt_s := C.lt_of_mem_activeTimePairs hs
      have hws1 : (w, s₁) ∈ T := hf.1 (Finset.mem_insert_self _ _)
      have hws2 : (w, s₂) ∈ T := hf.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      obtain ⟨σ, hσ, hTh⟩ := mem_prismStack_iff.mp
        (mem_prismStack_of_distinct_times hTK hws1 hws2 hlt_s).2
      have hest_K := C.spacetimeFlagComplex_le_spatiotemporalPrismComplex K t_k
        (mem_spacetimeFlag_image he)
      have hut_mem : (u, t_k) ∈ T := heT.subset (Finset.mem_image_of_mem _ (by simp))
      have hvt_mem : (v, t_k) ∈ T := heT.subset (Finset.mem_image_of_mem _ (by simp))
      have hne_tk : ∃ r ∈ T, r.2 ≠ t_k := by
        by_contra hnone; push Not at hnone
        exact hTnot (mem_spacetimeFlagComplex_of_forall_snd_eq hTK hnone)
      obtain ⟨r, hrT, hr2⟩ := hne_tk
      have hTeq : T = {(u, t_k), (v, t_k), r} := by
        have hsub : {(u, t_k), (v, t_k), r} ⊆ T := fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hnot1 : (u, t_k) ∉ ({(v, t_k), r} : Finset (V × ℝ)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
          rintro (⟨h1, _⟩ | ⟨_, h2⟩)
          · exact huv.ne h1
          · exact hr2 h2.symm
        have hcard3 : ({(u, t_k), (v, t_k), r} : Finset (V × ℝ)).card = 3 := by
          rw [Finset.card_insert_of_notMem hnot1,
            Finset.card_pair (fun h ↦ hr2 (congrArg Prod.snd h).symm)]
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      have hw_uv : w = u ∨ w = v := by
        have hw1 := hws1; have hw2 := hws2; rw [hTeq] at hw1 hw2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
        rcases hw1 with h1 | h1 | h1 <;> rcases hw2 with h2 | h2 | h2
        · exact Or.inl (congrArg Prod.fst h1)
        · exact Or.inl (congrArg Prod.fst h1)
        · exact Or.inl (congrArg Prod.fst h1)
        · exact Or.inr (congrArg Prod.fst h1)
        · exact Or.inr (congrArg Prod.fst h1)
        · exact Or.inr (congrArg Prod.fst h1)
        · exact Or.inl (congrArg Prod.fst h2)
        · exact Or.inr (congrArg Prod.fst h2)
        · exact absurd (h1.trans h2.symm) (fun h ↦ hlt_s.ne (congrArg Prod.snd h))
      rcases hw_uv with rfl | rfl
      · have hs_tk : s₁ = t_k ∨ s₂ = t_k := by
          have h1 := hws1; have h2 := hws2; rw [hTeq] at h1 h2
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at h1 h2
          rcases h1 with ⟨_, hs1⟩ | ⟨huv', _⟩ | h1r
          · exact Or.inl hs1
          · exact absurd huv' huv.ne
          · rcases h2 with ⟨_, hs2⟩ | ⟨huv', _⟩ | h2r
            · exact Or.inr hs2
            · exact absurd huv' huv.ne
            · exact absurd (h1r.2.trans h2r.2.symm) hlt_s.ne
        rcases hs_tk with rfl | rfl
        · exact absurd (fst_le_of_mem_hatcherPrism_pair hlt_s hTh hvt_mem hws2 rfl rfl)
            (not_le.mpr huv)
        · have hr_eq : r = (w, s₁) := by
            have h1 := hws1; rw [hTeq] at h1
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1
            rcases h1 with h | h | h
            · exact absurd (congrArg Prod.snd h) hlt_s.ne
            · exact absurd (congrArg Prod.fst h) huv.ne
            · exact h.symm
          have hvσ := fst_image_subset_of_mem_hatcherPrism hTh (Finset.mem_image_of_mem _ hvt_mem)
          refine Finset.mem_image.mpr ⟨{(v, s₁), (v, s₂)},
            temporal_partner_left huv hest_K hs hσ hvσ, ?_⟩
          rw [prismPhi_right huv.ne hlt_s.ne', hTeq, hr_eq]
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · have hs_tk : s₁ = t_k ∨ s₂ = t_k := by
          have h1 := hws1; have h2 := hws2; rw [hTeq] at h1 h2
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at h1 h2
          rcases h1 with ⟨huv', _⟩ | ⟨_, hs1⟩ | h1r
          · exact absurd huv' huv.ne.symm
          · exact Or.inl hs1
          · rcases h2 with ⟨huv', _⟩ | ⟨_, hs2⟩ | h2r
            · exact absurd huv' huv.ne.symm
            · exact Or.inr hs2
            · exact absurd (h1r.2.trans h2r.2.symm) hlt_s.ne
        rcases hs_tk with rfl | rfl
        · have hr_eq : r = (w, s₂) := by
            have h2 := hws2; rw [hTeq] at h2
            simp only [Finset.mem_insert, Finset.mem_singleton] at h2
            rcases h2 with h | h | h
            · exact absurd (congrArg Prod.fst h) huv.ne.symm
            · exact absurd (congrArg Prod.snd h) hlt_s.ne'
            · exact h.symm
          have huσ := fst_image_subset_of_mem_hatcherPrism hTh (Finset.mem_image_of_mem _ hut_mem)
          refine Finset.mem_image.mpr ⟨{(u, s₁), (u, s₂)},
            temporal_partner_right huv hest_K hs hσ huσ, ?_⟩
          rw [prismPhi_left hlt_s.ne, hTeq, hr_eq]
        · exact absurd (fst_le_of_mem_hatcherPrism_pair hlt_s hTh hws1 hut_mem rfl rfl)
            (not_le.mpr huv)
    rw [heq_set, himg_card, sub_self]

/-- Repaired monotonicity theorem for a persistent spatial edge `{u, v}` (`u < v`) at active time
`t_k` with slice gap `1 ≤ K` under hypotheses `(A1)`, `(A2)`, and vertex-order compatibility:
the uniform-weight Forman–Ricci curvature shift equals `|cof₂Prism| - |parallelPrism| ≥ 0`, with
equality iff every `T ∈ cof₂Prism C K t_k {u, v}` contains a temporal edge. -/
theorem prop_monotonicity {C : ContactSequence V} {K : ℕ} {t_k : ℝ} {u v : V}
    (huv : u < v)
    (hA1 : ∃ δ : ℕ, 1 ≤ δ ∧ δ ≤ K ∧ ∃ k₀ : Fin C.activeTimesList.length,
      C.activeTimesList[k₀] = t_k ∧ ∀ j : Fin C.activeTimesList.length,
        (j.1 ≤ k₀.1 → k₀.1 - j.1 ≤ δ → ({u, v} : Finset V) ∈
          C.spatialFlagComplex C.activeTimesList[j]) ∧
        (k₀.1 ≤ j.1 → j.1 - k₀.1 ≤ δ → ({u, v} : Finset V) ∈
          C.spatialFlagComplex C.activeTimesList[j]))
    (hA2 : ∀ e' ∈ parallelPrism C K t_k {u, v},
      ∃ t' : ℝ, ((t_k, t') ∈ C.activeTimePairs K ∨ (t', t_k) ∈ C.activeTimePairs K) ∧
        ∃ σ ∈ C.spatialFlagComplex t_k ⊓ C.spatialFlagComplex t',
          ({u, v} : Finset V) ⊆ σ ∧
            (e' ∈ hatcherPrism σ t_k t' ∨ e' ∈ hatcherPrism σ t' t_k))
    (hOrd : ∀ t' : ℝ, ((t_k, t') ∈ C.activeTimePairs K ∨ (t', t_k) ∈ C.activeTimePairs K) →
      ∀ σ ∈ C.spatialFlagComplex t_k ⊓ C.spatialFlagComplex t',
        ({u, v} : Finset V) ⊆ σ → ∀ w ∈ σ, ¬ (u < w ∧ w < v)) :
    (formanCurvature (C.spatiotemporalPrismComplex K) (fun _ ↦ 1)
        (({u, v} : Finset V).image (fun x ↦ (x, t_k))) -
      formanCurvature (C.spatialFlagComplex t_k) (fun _ ↦ 1) {u, v} =
        ((cof₂Prism C K t_k {u, v}).card : ℝ) - ((parallelPrism C K t_k {u, v}).card : ℝ)) ∧
    0 ≤ formanCurvature (C.spatiotemporalPrismComplex K) (fun _ ↦ 1)
        (({u, v} : Finset V).image (fun x ↦ (x, t_k))) -
      formanCurvature (C.spatialFlagComplex t_k) (fun _ ↦ 1) {u, v} ∧
    (formanCurvature (C.spatiotemporalPrismComplex K) (fun _ ↦ 1)
          (({u, v} : Finset V).image (fun x ↦ (x, t_k))) -
        formanCurvature (C.spatialFlagComplex t_k) (fun _ ↦ 1) {u, v} = 0 ↔
      ∀ T ∈ cof₂Prism C K t_k {u, v}, ∃ f ∈ T.powersetCard 2, C.IsTemporalEdge K f) := by
  obtain ⟨δ, _, _, k₀, hk₀, hall⟩ := hA1
  have he : ({u, v} : Finset V) ∈ C.spatialFlagComplex t_k := by
    have h0 := (hall k₀).1 le_rfl (by simp)
    rwa [hk₀] at h0
  refine ⟨formanCurvature_spatialEdge_sub_eq_card_sub C K he (Finset.card_pair huv.ne),
    monotonicity_ge_zero huv he hA2 hOrd, monotonicity_eq_zero_iff huv he hA2 hOrd⟩

/-- Endpoint-symmetric form of `prop_monotonicity` for any `u ≠ v`, requiring that no persistent
simplex `σ ⊇ {u, v}` contains a vertex strictly between the two endpoints of `{u, v}`. -/
theorem prop_monotonicity_of_ne {C : ContactSequence V} {K : ℕ} {t_k : ℝ} {u v : V}
    (huv : u ≠ v)
    (hA1 : ∃ δ : ℕ, 1 ≤ δ ∧ δ ≤ K ∧ ∃ k₀ : Fin C.activeTimesList.length,
      C.activeTimesList[k₀] = t_k ∧ ∀ j : Fin C.activeTimesList.length,
        (j.1 ≤ k₀.1 → k₀.1 - j.1 ≤ δ → ({u, v} : Finset V) ∈
          C.spatialFlagComplex C.activeTimesList[j]) ∧
        (k₀.1 ≤ j.1 → j.1 - k₀.1 ≤ δ → ({u, v} : Finset V) ∈
          C.spatialFlagComplex C.activeTimesList[j]))
    (hA2 : ∀ e' ∈ parallelPrism C K t_k {u, v},
      ∃ t' : ℝ, ((t_k, t') ∈ C.activeTimePairs K ∨ (t', t_k) ∈ C.activeTimePairs K) ∧
        ∃ σ ∈ C.spatialFlagComplex t_k ⊓ C.spatialFlagComplex t',
          ({u, v} : Finset V) ⊆ σ ∧
            (e' ∈ hatcherPrism σ t_k t' ∨ e' ∈ hatcherPrism σ t' t_k))
    (hOrd : ∀ t' : ℝ, ((t_k, t') ∈ C.activeTimePairs K ∨ (t', t_k) ∈ C.activeTimePairs K) →
      ∀ σ ∈ C.spatialFlagComplex t_k ⊓ C.spatialFlagComplex t',
        ({u, v} : Finset V) ⊆ σ →
          ∀ x ∈ ({u, v} : Finset V), ∀ y ∈ ({u, v} : Finset V), ∀ w ∈ σ, ¬ (x < w ∧ w < y)) :
    (formanCurvature (C.spatiotemporalPrismComplex K) (fun _ ↦ 1)
        (({u, v} : Finset V).image (fun x ↦ (x, t_k))) -
      formanCurvature (C.spatialFlagComplex t_k) (fun _ ↦ 1) {u, v} =
        ((cof₂Prism C K t_k {u, v}).card : ℝ) - ((parallelPrism C K t_k {u, v}).card : ℝ)) ∧
    0 ≤ formanCurvature (C.spatiotemporalPrismComplex K) (fun _ ↦ 1)
        (({u, v} : Finset V).image (fun x ↦ (x, t_k))) -
      formanCurvature (C.spatialFlagComplex t_k) (fun _ ↦ 1) {u, v} ∧
    (formanCurvature (C.spatiotemporalPrismComplex K) (fun _ ↦ 1)
          (({u, v} : Finset V).image (fun x ↦ (x, t_k))) -
        formanCurvature (C.spatialFlagComplex t_k) (fun _ ↦ 1) {u, v} = 0 ↔
      ∀ T ∈ cof₂Prism C K t_k {u, v}, ∃ f ∈ T.powersetCard 2, C.IsTemporalEdge K f) := by
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · exact prop_monotonicity hlt hA1 hA2 (fun t' ht' σ hσ heσ w hw ↦
      hOrd t' ht' σ hσ heσ u (by simp) v (by simp) w hw)
  · rw [Finset.pair_comm u v] at hA1 hA2 hOrd ⊢
    exact prop_monotonicity hgt hA1 hA2 (fun t' ht' σ hσ heσ w hw ↦
      hOrd t' ht' σ hσ heσ v (by simp) u (by simp) w hw)

end MonotonicityTheorem

end Papers.arxiv_2605_15685

end

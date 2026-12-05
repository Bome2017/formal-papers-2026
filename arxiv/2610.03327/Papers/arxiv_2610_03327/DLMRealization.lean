module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiming Ding, Wolfgang Steiner, Yun Sun,
   "Open dynamical systems in topologically expansive decreasing Lorenz maps", arXiv:2610.03327,
   https://arxiv.org/abs/2610.03327. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_03327/README.md.
-/

public import Papers.arxiv_2610_03327.LorenzOrder

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Realization of General Decreasing Lorenz Maps from Weak-Admissible Pairs

This module establishes, in Lean with standard axioms, the realization theorem for general
decreasing Lorenz maps from weak-admissible kneading pairs satisfying the strict upward jump
ordering $\sigma(k_-) \prec \sigma(k_+)$.

Given $(k_-, k_+) \in 1\{1, 2\}^{\mathbb{N}} \times 2\{1, 2\}^{\mathbb{N}}$ with
$k_-, k_+ \in \Omega(k_-, k_+)$ and $\sigma(k_-) \prec \sigma(k_+)$, we construct a countable
order-dense, shift-bi-invariant subset of $\Omega(k_-, k_+)$ containing all cylinder extrema,
build cumulative atomic interval endpoints $[L(\omega), R(\omega)] \subseteq [0, 1]$, and piece
together affine orientation-reversing branch maps to obtain a decreasing Lorenz map $g$ with
critical point $c = R(k_-) = L(k_+)$, kneading invariants $(k_-, k_+)$, and kneading space
$\Omega(g) = \Omega(k_-, k_+)$.

## Main declarations

* `Papers.arxiv_2610_03327.exists_dlm_of_isWeakAdmissible`: every weak-admissible pair
  $(k_-, k_+) \in 1\{1, 2\}^{\mathbb{N}} \times 2\{1, 2\}^{\mathbb{N}}$ satisfying
  $\sigma(k_-) \prec \sigma(k_+)$ is realized as the kneading pair of a decreasing Lorenz map $g$
  with $\Omega(g) = \Omega(k_-, k_+)$.

## Source correspondence

* `revised.tex` (`arXiv:2610.03327`):
  - Section 4.1: `exists_dlm_of_isWeakAdmissible`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_03327

open Filter Function Set SymbolicDynamics.FullShift
open scoped Topology

/-! ### 1. Realization of general decreasing Lorenz maps from weak-admissible pairs -/

private def cylOmega (kNeg kPos : ℕ → Sym) (n : ℕ) (w : Fin n → Sym) : Set (ℕ → Sym) :=
  {ω ∈ omegaSpace kNeg kPos | prefixWord ω n = w}

private theorem isClosed_cylOmega (kNeg kPos : ℕ → Sym) (n : ℕ) (w : Fin n → Sym) :
    IsClosed (cylOmega kNeg kPos n w) :=
  (isClosed_omegaSpace kNeg kPos).inter
    ((isClosed_discrete ({w} : Set (Fin n → Sym))).preimage (continuous_prefixWord n))

private noncomputable def cylMin (kNeg kPos : ℕ → Sym) (n : ℕ) (w : Fin n → Sym) : ℕ → Sym := by
  classical
  exact if h : (cylOmega kNeg kPos n w).Nonempty then
    (exists_altMin_of_isClosed_nonempty (isClosed_cylOmega kNeg kPos n w) h).choose
  else eZero

private noncomputable def cylMax (kNeg kPos : ℕ → Sym) (n : ℕ) (w : Fin n → Sym) : ℕ → Sym := by
  classical
  exact if h : (cylOmega kNeg kPos n w).Nonempty then
    (exists_altMax_of_isClosed_nonempty (isClosed_cylOmega kNeg kPos n w) h).choose
  else eZero

private theorem cylMin_spec {kNeg kPos : ℕ → Sym} {n : ℕ} {w : Fin n → Sym}
    (h : (cylOmega kNeg kPos n w).Nonempty) :
    cylMin kNeg kPos n w ∈ cylOmega kNeg kPos n w ∧
      ∀ x ∈ cylOmega kNeg kPos n w, altLe (cylMin kNeg kPos n w) x := by
  classical
  unfold cylMin
  rw [dite_eq_left h]
  exact (exists_altMin_of_isClosed_nonempty (isClosed_cylOmega kNeg kPos n w) h).choose_spec

private theorem cylMax_spec {kNeg kPos : ℕ → Sym} {n : ℕ} {w : Fin n → Sym}
    (h : (cylOmega kNeg kPos n w).Nonempty) :
    cylMax kNeg kPos n w ∈ cylOmega kNeg kPos n w ∧
      ∀ x ∈ cylOmega kNeg kPos n w, altLe x (cylMax kNeg kPos n w) := by
  classical
  unfold cylMax
  rw [dite_eq_left h]
  exact (exists_altMax_of_isClosed_nonempty (isClosed_cylOmega kNeg kPos n w) h).choose_spec

private noncomputable def dlmSeedSet (kNeg kPos : ℕ → Sym) : Set (ℕ → Sym) :=
  {eZero, eOne, kNeg, kPos} ∪
    ⋃ (n : ℕ) (w : Fin n → Sym), {cylMin kNeg kPos n w, cylMax kNeg kPos n w}

private theorem dlmSeedSet_subset_omegaSpace {kNeg kPos : ℕ → Sym}
    (hAdm : IsWeakAdmissible kNeg kPos) :
    dlmSeedSet kNeg kPos ⊆ omegaSpace kNeg kPos := by
  rintro ω (hbase | hcyl)
  · rcases hbase with rfl | rfl | rfl | rfl
    · exact eZero_mem_omegaSpace kNeg kPos
    · exact eOne_mem_omegaSpace kNeg kPos
    · exact hAdm.1
    · exact hAdm.2
  · obtain ⟨n, w, hmem⟩ := mem_iUnion₂.mp hcyl
    classical
    by_cases hne : (cylOmega kNeg kPos n w).Nonempty
    · rcases hmem with rfl | rfl
      · exact (cylMin_spec hne).1.1
      · exact (cylMax_spec hne).1.1
    · rcases hmem with rfl | rfl <;>
        [unfold cylMin; unfold cylMax] <;>
        rw [dite_eq_right hne] <;>
        exact eZero_mem_omegaSpace kNeg kPos

private theorem countable_dlmSeedSet (kNeg kPos : ℕ → Sym) :
    (dlmSeedSet kNeg kPos).Countable := by
  refine ((countable_singleton eZero).union
    ((countable_singleton eOne).union
      ((countable_singleton kNeg).union (countable_singleton kPos)))).union ?_
  exact countable_iUnion fun n ↦ countable_iUnion fun w ↦
    (countable_singleton _).union (countable_singleton _)

private noncomputable def dlmDenseSet (kNeg kPos : ℕ → Sym) : Set (ℕ → Sym) :=
  {ω ∈ omegaSpace kNeg kPos | ∃ m n : ℕ, shift m ω ∈ shift n '' dlmSeedSet kNeg kPos}

private theorem dlmDenseSet_subset_omegaSpace (kNeg kPos : ℕ → Sym) :
    dlmDenseSet kNeg kPos ⊆ omegaSpace kNeg kPos := fun _ h ↦ h.1

private theorem subset_dlmDenseSet_of_seed {kNeg kPos : ℕ → Sym}
    (hAdm : IsWeakAdmissible kNeg kPos) :
    dlmSeedSet kNeg kPos ⊆ dlmDenseSet kNeg kPos := fun ω hω ↦
  ⟨dlmSeedSet_subset_omegaSpace hAdm hω, 0, 0, by simpa using hω⟩

private theorem countable_dlmDenseSet (kNeg kPos : ℕ → Sym) :
    (dlmDenseSet kNeg kPos).Countable := by
  have hsub : dlmDenseSet kNeg kPos ⊆
      ⋃ (m : ℕ) (n : ℕ), ⋃ d ∈ dlmSeedSet kNeg kPos,
        range (fun w : Fin m → Sym ↦ prependWord w (shift n d)) := by
    rintro ω ⟨_, m, n, d, hd, hshift⟩
    refine mem_iUnion₂.mpr ⟨m, n, mem_biUnion hd ⟨prefixWord ω m, ?_⟩⟩
    dsimp only
    rw [hshift, prependWord_prefixWord_shift]
  refine Countable.mono hsub (countable_iUnion fun m ↦ countable_iUnion fun n ↦ ?_)
  exact (countable_dlmSeedSet kNeg kPos).biUnion fun _ _ ↦ countable_range _

private theorem mem_dlmDenseSet_iff_shift_one {kNeg kPos : ℕ → Sym} {ω : ℕ → Sym}
    (hω : ω ∈ omegaSpace kNeg kPos) :
    ω ∈ dlmDenseSet kNeg kPos ↔ shift 1 ω ∈ dlmDenseSet kNeg kPos := by
  refine ⟨fun ⟨_, m, n, d, hd, hmn⟩ ↦ ⟨mapsTo_shift_omegaSpace kNeg kPos 1 hω, m, n + 1, d, hd, ?_⟩,
    fun ⟨_, m, n, d, hd, hmn⟩ ↦ ⟨hω, m + 1, n, d, hd, ?_⟩⟩
  · rw [← shift_add, add_comm 1 m, shift_add, hmn, ← shift_add]
  · rwa [add_comm m 1, shift_add]

private theorem exists_mem_dlmDenseSet_between {kNeg kPos u v : ℕ → Sym}
    (hAdm : IsWeakAdmissible kNeg kPos)
    (hz : ∃ z ∈ omegaSpace kNeg kPos, altLt u z ∧ altLt z v) :
    ∃ d ∈ dlmDenseSet kNeg kPos, altLt u d ∧ altLt d v := by
  obtain ⟨z, hzΩ, huz, hzv⟩ := hz
  obtain ⟨M₁, hM₁⟩ := exists_prefix_of_altLt huz
  obtain ⟨M₂, hM₂⟩ := exists_prefix_of_altLt hzv
  let N := max M₁ M₂
  have hne : (cylOmega kNeg kPos N (prefixWord z N)).Nonempty := ⟨z, hzΩ, rfl⟩
  obtain ⟨hmin_mem, _⟩ := cylMin_spec hne
  let d := cylMin kNeg kPos N (prefixWord z N)
  have hd_seed : d ∈ dlmSeedSet kNeg kPos :=
    Or.inr (mem_iUnion₂.mpr ⟨N, prefixWord z N, Or.inl rfl⟩)
  have hp₁ : prefixWord d M₁ = prefixWord z M₁ :=
    prefixWord_eq_iff.mpr fun j hj ↦
      prefixWord_eq_iff.mp hmin_mem.2 j (hj.trans_le (le_max_left M₁ M₂))
  have hp₂ : prefixWord d M₂ = prefixWord z M₂ :=
    prefixWord_eq_iff.mpr fun j hj ↦
      prefixWord_eq_iff.mp hmin_mem.2 j (hj.trans_le (le_max_right M₁ M₂))
  exact ⟨d, subset_dlmDenseSet_of_seed hAdm hd_seed, hM₁ u d rfl hp₁, hM₂ d v hp₂ rfl⟩

private theorem continuousOn_Icc_of_strictAntiOn_surj {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hanti : StrictAntiOn f (Icc a b)) (hsurj : f '' Icc a b = Icc (f b) (f a)) :
    ContinuousOn f (Icc a b) := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hleft : ∃ δ₁ > 0, ∀ y ∈ Icc a b, x - δ₁ < y → f y < f x + ε := by
    rcases hx.1.eq_or_lt with rfl | hax
    · exact ⟨1, one_pos, fun y hy _ ↦
        (hanti.antitoneOn ⟨le_rfl, hab.le⟩ hy hy.1).trans_lt (by linarith)⟩
    · have hfx_lt_fa : f x < f a := hanti ⟨le_rfl, hab.le⟩ hx hax
      let v := min (f a) (f x + ε / 2)
      have hv_gt : f x < v := lt_min hfx_lt_fa (by linarith)
      have hv_mem : v ∈ Icc (f b) (f a) :=
        ⟨(hanti.antitoneOn hx ⟨hab.le, le_rfl⟩ hx.2).trans hv_gt.le, min_le_left _ _⟩
      rw [← hsurj] at hv_mem
      obtain ⟨x₁, hx₁, hfx₁⟩ := hv_mem
      have hx₁_lt : x₁ < x := by
        by_contra hge
        exact not_le_of_gt hv_gt (hfx₁ ▸ hanti.antitoneOn hx hx₁ (not_lt.mp hge))
      refine ⟨x - x₁, sub_pos.mpr hx₁_lt, fun y hy hyx ↦ ?_⟩
      have hlt_v : f y < v := hfx₁ ▸ hanti hx₁ hy (by linarith)
      exact hlt_v.trans_le ((min_le_right _ _).trans (by linarith))
  have hright : ∃ δ₂ > 0, ∀ y ∈ Icc a b, y < x + δ₂ → f x - ε < f y := by
    rcases hx.2.eq_or_lt with rfl | hxb
    · exact ⟨1, one_pos, fun y hy _ ↦
        (by linarith : f x - ε < f x).trans_le (hanti.antitoneOn hy ⟨hab.le, le_rfl⟩ hy.2)⟩
    · have hfb_lt_fx : f b < f x := hanti hx ⟨hab.le, le_rfl⟩ hxb
      let u := max (f b) (f x - ε / 2)
      have hu_lt : u < f x := max_lt hfb_lt_fx (by linarith)
      have hu_mem : u ∈ Icc (f b) (f a) :=
        ⟨le_max_left _ _, hu_lt.le.trans (hanti.antitoneOn ⟨le_rfl, hab.le⟩ hx hx.1)⟩
      rw [← hsurj] at hu_mem
      obtain ⟨x₂, hx₂, hfx₂⟩ := hu_mem
      have hx_lt_x₂ : x < x₂ := by
        by_contra hle
        exact not_le_of_gt hu_lt (hfx₂ ▸ hanti.antitoneOn hx₂ hx (not_lt.mp hle))
      refine ⟨x₂ - x, sub_pos.mpr hx_lt_x₂, fun y hy hyx ↦ ?_⟩
      have hu_lt_fy : u < f y := hfx₂ ▸ hanti hy hx₂ (by linarith)
      exact (by linarith [le_max_right (f b) (f x - ε / 2)] : f x - ε < u).trans hu_lt_fy
  obtain ⟨δ₁, hδ₁, h₁⟩ := hleft
  obtain ⟨δ₂, hδ₂, h₂⟩ := hright
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_lt_iff] at hdist ⊢
  exact ⟨by linarith [h₁ y hy (by linarith [min_le_left δ₁ δ₂])],
    by linarith [h₂ y hy (by linarith [min_le_right δ₁ δ₂])]⟩

private noncomputable def dlmWeight {kNeg kPos : ℕ → Sym} :
    dlmDenseSet kNeg kPos → ℝ := by
  let hcnt : Countable (dlmDenseSet kNeg kPos) := (countable_dlmDenseSet kNeg kPos).to_subtype
  let enc : dlmDenseSet kNeg kPos → ℕ :=
    (@Countable.exists_injective_nat _ hcnt).choose
  let raw : dlmDenseSet kNeg kPos → ℝ := fun d ↦ (1 / 2 : ℝ) ^ (enc d + 1)
  exact fun d ↦ raw d / (∑' d' : dlmDenseSet kNeg kPos, raw d')

private theorem dlmWeight_spec {kNeg kPos : ℕ → Sym} (hAdm : IsWeakAdmissible kNeg kPos) :
    (∀ d : dlmDenseSet kNeg kPos, 0 < dlmWeight d) ∧
      Summable (dlmWeight (kNeg := kNeg) (kPos := kPos)) ∧
      (∑' d : dlmDenseSet kNeg kPos, dlmWeight d) = 1 := by
  let hcnt : Countable (dlmDenseSet kNeg kPos) := (countable_dlmDenseSet kNeg kPos).to_subtype
  let hex := @Countable.exists_injective_nat _ hcnt
  let enc : dlmDenseSet kNeg kPos → ℕ := hex.choose
  have henc_inj : Function.Injective enc := hex.choose_spec
  let raw : dlmDenseSet kNeg kPos → ℝ := fun d ↦ (1 / 2 : ℝ) ^ (enc d + 1)
  have hraw_pos : ∀ d, 0 < raw d := fun d ↦ pow_pos (by norm_num) _
  have hinj_succ : Function.Injective (fun d : dlmDenseSet kNeg kPos ↦ enc d + 1) :=
    fun a b h ↦ henc_inj (Nat.succ.inj h)
  have hraw_sum : Summable raw := summable_geometric_two.comp_injective hinj_succ
  let d₀ : dlmDenseSet kNeg kPos :=
    ⟨eZero, subset_dlmDenseSet_of_seed hAdm (Or.inl (Or.inl rfl))⟩
  have hZ_pos : 0 < ∑' d, raw d :=
    (hraw_pos d₀).trans_le (hraw_sum.le_tsum d₀ fun d _ ↦ (hraw_pos d).le)
  have hdef : dlmWeight (kNeg := kNeg) (kPos := kPos) = fun d ↦ raw d / (∑' d', raw d') := rfl
  rw [hdef]
  refine ⟨fun d ↦ div_pos (hraw_pos d) hZ_pos, hraw_sum.div_const _, ?_⟩
  rw [tsum_div_const, div_self hZ_pos.ne']

private noncomputable def dlmL (kNeg kPos ω : ℕ → Sym) : ℝ := by
  classical
  exact ∑' d : dlmDenseSet kNeg kPos, if altLt d.1 ω then dlmWeight d else 0

private noncomputable def dlmR (kNeg kPos ω : ℕ → Sym) : ℝ := by
  classical
  exact ∑' d : dlmDenseSet kNeg kPos, if altLe d.1 ω then dlmWeight d else 0

private theorem summable_dlmWeight_ite {kNeg kPos : ℕ → Sym} (hAdm : IsWeakAdmissible kNeg kPos)
    (P : dlmDenseSet kNeg kPos → Prop) [DecidablePred P] :
    Summable (fun d : dlmDenseSet kNeg kPos ↦ if P d then dlmWeight d else 0) := by
  obtain ⟨hw_pos, hw_sum, _⟩ := dlmWeight_spec hAdm
  refine Summable.of_nonneg_of_le (fun d ↦ ?_) (fun d ↦ ?_) hw_sum
  · split_ifs <;> [exact (hw_pos d).le; exact le_rfl]
  · split_ifs <;> [exact le_rfl; exact (hw_pos d).le]

private theorem dlmL_eZero {kNeg kPos : ℕ → Sym} : dlmL kNeg kPos eZero = 0 := by
  classical
  simp [dlmL]

private theorem dlmR_eOne {kNeg kPos : ℕ → Sym} (hAdm : IsWeakAdmissible kNeg kPos) :
    dlmR kNeg kPos eOne = 1 := by
  classical
  unfold dlmR
  simp only [altLe_eOne, ite_true]
  exact (dlmWeight_spec hAdm).2.2

private theorem dlmL_nonneg {kNeg kPos : ℕ → Sym} (hAdm : IsWeakAdmissible kNeg kPos)
    (ω : ℕ → Sym) : 0 ≤ dlmL kNeg kPos ω := by
  classical
  obtain ⟨hw_pos, _, _⟩ := dlmWeight_spec hAdm
  exact tsum_nonneg fun d ↦ by split_ifs <;> [exact (hw_pos d).le; exact le_rfl]

private theorem dlmR_le_one {kNeg kPos : ℕ → Sym} (hAdm : IsWeakAdmissible kNeg kPos)
    (ω : ℕ → Sym) : dlmR kNeg kPos ω ≤ 1 := by
  classical
  obtain ⟨hw_pos, hw_sum, hw_tot⟩ := dlmWeight_spec hAdm
  rw [← hw_tot]
  exact (summable_dlmWeight_ite hAdm _).tsum_le_tsum
    (fun d ↦ by split_ifs <;> [exact le_rfl; exact (hw_pos d).le]) hw_sum

private theorem dlmR_sub_dlmL {kNeg kPos ω : ℕ → Sym} (hAdm : IsWeakAdmissible kNeg kPos) :
    (ω ∈ dlmDenseSet kNeg kPos →
      dlmL kNeg kPos ω < dlmR kNeg kPos ω) ∧
    (ω ∉ dlmDenseSet kNeg kPos →
      dlmL kNeg kPos ω = dlmR kNeg kPos ω) := by
  classical
  obtain ⟨hw_pos, _, _⟩ := dlmWeight_spec hAdm
  refine ⟨fun hω ↦ ?_, fun hω ↦ ?_⟩
  · let d₀ : dlmDenseSet kNeg kPos := ⟨ω, hω⟩
    have hsum1 := summable_dlmWeight_ite hAdm (fun d ↦ altLt d.1 ω)
    have hsum2 := summable_dlmWeight_ite hAdm (fun d ↦ d = d₀)
    have hpoint : ∀ d : dlmDenseSet kNeg kPos,
        (if altLe d.1 ω then dlmWeight d else 0) =
          (if altLt d.1 ω then dlmWeight d else 0) + (if d = d₀ then dlmWeight d else 0) := by
      intro d
      by_cases heq : d = d₀
      · subst heq; simp [d₀, altLt_irrefl]
      · have hne : d.1 ≠ ω := fun h ↦ heq (Subtype.ext h)
        by_cases hlt : altLt d.1 ω
        · simp [heq, hlt, altLe_of_altLt hlt]
        · have hnle : ¬ altLe d.1 ω := fun hle ↦ hlt (altLt_iff_altLe_and_ne.mpr ⟨hle, hne⟩)
          simp [heq, hlt, hnle]
    have hR : dlmR kNeg kPos ω = dlmL kNeg kPos ω + dlmWeight d₀ := by
      unfold dlmR dlmL
      simp_rw [hpoint, hsum1.tsum_add hsum2, tsum_ite_eq]
    linarith [hw_pos d₀]
  · unfold dlmL dlmR
    congr 1; ext d
    have hne : d.1 ≠ ω := fun h ↦ hω (h ▸ d.2)
    by_cases hlt : altLt d.1 ω
    · simp [hlt, altLe_of_altLt hlt]
    · have hnle : ¬ altLe d.1 ω := fun hle ↦ hlt (altLt_iff_altLe_and_ne.mpr ⟨hle, hne⟩)
      simp [hlt, hnle]

private theorem dlmL_le_dlmR {kNeg kPos : ℕ → Sym} (hAdm : IsWeakAdmissible kNeg kPos)
    (ω : ℕ → Sym) : dlmL kNeg kPos ω ≤ dlmR kNeg kPos ω := by
  by_cases hω : ω ∈ dlmDenseSet kNeg kPos
  · exact ((dlmR_sub_dlmL hAdm).1 hω).le
  · exact ((dlmR_sub_dlmL hAdm).2 hω).le

private theorem dlmR_le_dlmL_of_altLt {kNeg kPos u v : ℕ → Sym}
    (hAdm : IsWeakAdmissible kNeg kPos) (huv : altLt u v) :
    dlmR kNeg kPos u ≤ dlmL kNeg kPos v ∧
      (dlmR kNeg kPos u = dlmL kNeg kPos v ↔
        ¬ ∃ z ∈ omegaSpace kNeg kPos, altLt u z ∧ altLt z v) := by
  classical
  obtain ⟨hw_pos, _, _⟩ := dlmWeight_spec hAdm
  have hsumR := summable_dlmWeight_ite hAdm (fun d ↦ altLe d.1 u)
  have hsumG := summable_dlmWeight_ite hAdm (fun d ↦ altLt u d.1 ∧ altLt d.1 v)
  have hpoint : ∀ d : dlmDenseSet kNeg kPos,
      (if altLt d.1 v then dlmWeight d else 0) =
        (if altLe d.1 u then dlmWeight d else 0) +
          (if altLt u d.1 ∧ altLt d.1 v then dlmWeight d else 0) := by
    intro d
    by_cases hle : altLe d.1 u
    · have hlt_v : altLt d.1 v := altLt_of_altLe_of_altLt hle huv
      have hnot_u : ¬ altLt u d.1 := not_altLt_iff_altLe.mpr hle
      simp [hle, hlt_v, hnot_u]
    · have hgt_u : altLt u d.1 := not_altLe_iff_altLt.mp hle
      by_cases hlt_v : altLt d.1 v <;> simp [hle, hgt_u, hlt_v]
  have hdiff : dlmL kNeg kPos v = dlmR kNeg kPos u +
      ∑' d : dlmDenseSet kNeg kPos, if altLt u d.1 ∧ altLt d.1 v then dlmWeight d else 0 := by
    unfold dlmL dlmR
    simp_rw [hpoint, hsumR.tsum_add hsumG]
  have hgap_nonneg : 0 ≤ ∑' d : dlmDenseSet kNeg kPos,
      if altLt u d.1 ∧ altLt d.1 v then dlmWeight d else 0 :=
    tsum_nonneg fun d ↦ by split_ifs <;> [exact (hw_pos d).le; exact le_rfl]
  refine ⟨by linarith, ⟨fun heq hz ↦ ?_, fun hnone ↦ ?_⟩⟩
  · obtain ⟨d, hdD, hud, hdv⟩ := exists_mem_dlmDenseSet_between hAdm hz
    let d₀ : dlmDenseSet kNeg kPos := ⟨d, hdD⟩
    have hpos_d₀ : dlmWeight d₀ ≤ ∑' d' : dlmDenseSet kNeg kPos,
        if altLt u d'.1 ∧ altLt d'.1 v then dlmWeight d' else 0 := by
      simpa [d₀, hud, hdv] using hsumG.le_tsum d₀ fun d' _ ↦ by
        split_ifs <;> [exact (hw_pos d').le; exact le_rfl]
    linarith [hw_pos d₀]
  · have hzero : (∑' d : dlmDenseSet kNeg kPos,
        if altLt u d.1 ∧ altLt d.1 v then dlmWeight d else 0) = 0 := by
      have hfun : ∀ d : dlmDenseSet kNeg kPos,
          (if altLt u d.1 ∧ altLt d.1 v then dlmWeight d else 0) = 0 := fun d ↦
        ite_eq_right_iff.mpr fun h ↦ (hnone ⟨d.1, d.2.1, h.1, h.2⟩).elim
      simp_rw [hfun, tsum_zero]
    linarith

private theorem isOpen_dlmR_lt {kNeg kPos : ℕ → Sym} (hAdm : IsWeakAdmissible kNeg kPos)
    (x : ℝ) : IsOpen {ω : ℕ → Sym | dlmR kNeg kPos ω < x} := by
  classical
  obtain ⟨hw_pos, hw_sum, hw_tot⟩ := dlmWeight_spec hAdm
  rw [isOpen_iff_forall_mem_open]
  intro ω (hω : dlmR kNeg kPos ω < x)
  let ε := (x - dlmR kNeg kPos ω) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hhas := hw_tot ▸ hw_sum.hasSum
  have hev : ∀ᶠ F : Finset (dlmDenseSet kNeg kPos) in atTop,
      1 - ∑ d ∈ F, dlmWeight d < ε := by
    have htend : Tendsto (fun F ↦ ∑ d ∈ F, dlmWeight d) atTop (𝓝 1) := hhas
    exact (htend.eventually (Ioi_mem_nhds (by linarith : 1 - ε < 1))).mono
      fun F (hF : 1 - ε < ∑ d ∈ F, dlmWeight d) ↦ by linarith
  obtain ⟨F, hF⟩ := hev.exists
  let F_gt := F.filter fun d ↦ altLt ω d.1
  let U : Set (ℕ → Sym) := ⋂ d ∈ F_gt, {ν : ℕ → Sym | altLt ν d.1}
  have hU_open : IsOpen U := isOpen_biInter_finset fun d _ ↦ isOpen_altLt_left d.1
  have hω_mem : ω ∈ U := mem_iInter₂.mpr fun d hd ↦ (Finset.mem_filter.mp hd).2
  refine ⟨U, fun ν hν ↦ ?_, hU_open, hω_mem⟩
  change dlmR kNeg kPos ν < x
  have hsumRν := summable_dlmWeight_ite hAdm (fun d ↦ altLe d.1 ν)
  have hsum_out := summable_dlmWeight_ite hAdm (fun d ↦ d ∉ F)
  have hsplit : ∀ d : dlmDenseSet kNeg kPos,
      (if altLe d.1 ν then dlmWeight d else 0) ≤
        (if d ∈ F ∧ altLe d.1 ω then dlmWeight d else 0) +
          (if d ∉ F then dlmWeight d else 0) := by
    intro d
    by_cases hdF : d ∈ F
    · by_cases hleν : altLe d.1 ν
      · have hnlt : ¬ altLt ω d.1 := fun hlt ↦
          not_altLt_iff_altLe.mpr hleν (mem_iInter₂.mp hν d (Finset.mem_filter.mpr ⟨hdF, hlt⟩))
        have hleω : altLe d.1 ω := not_altLt_iff_altLe.mp hnlt
        simp [hdF, hleν, hleω]
      · by_cases hleω : altLe d.1 ω <;> simp [hdF, hleν, hleω, (hw_pos d).le]
    · by_cases hleν : altLe d.1 ν <;> simp [hdF, hleν, (hw_pos d).le]
  have hsum_in := summable_dlmWeight_ite hAdm (fun d ↦ d ∈ F ∧ altLe d.1 ω)
  have hle1 : dlmR kNeg kPos ν ≤
      (∑' d, if d ∈ F ∧ altLe d.1 ω then dlmWeight d else 0) +
        (∑' d, if d ∉ F then dlmWeight d else 0) := by
    rw [← hsum_in.tsum_add hsum_out]
    exact hsumRν.tsum_le_tsum hsplit (hsum_in.add hsum_out)
  have hle_in : (∑' d, if d ∈ F ∧ altLe d.1 ω then dlmWeight d else 0) ≤ dlmR kNeg kPos ω :=
    hsum_in.tsum_le_tsum (fun d ↦ by
      by_cases h1 : d ∈ F <;> by_cases h2 : altLe d.1 ω <;> simp [h1, h2, (hw_pos d).le])
      (summable_dlmWeight_ite hAdm _)
  have hout_eq : (∑' d, if d ∉ F then dlmWeight d else 0) = 1 - ∑ d ∈ F, dlmWeight d := by
    have hsum_F := summable_dlmWeight_ite hAdm (fun d ↦ d ∈ F)
    have htot : (∑' d, if d ∈ F then dlmWeight d else 0) +
        (∑' d, if d ∉ F then dlmWeight d else 0) = 1 := by
      rw [← hsum_F.tsum_add hsum_out]
      have hp : (fun d : dlmDenseSet kNeg kPos ↦
          (if d ∈ F then dlmWeight d else 0) + (if d ∉ F then dlmWeight d else 0)) =
          dlmWeight := by ext d; by_cases h : d ∈ F <;> simp [h]
      rw [hp, hw_tot]
    have hfin : (∑' d, if d ∈ F then dlmWeight d else 0) = ∑ d ∈ F, dlmWeight d := by
      rw [tsum_eq_sum (s := F) fun d hd ↦ ite_eq_right hd]
      exact Finset.sum_congr rfl fun d hd ↦ ite_eq_left hd
    linarith
  dsimp [ε] at hF
  linarith

private theorem exists_omega_mem_dlmIcc {kNeg kPos : ℕ → Sym}
    (hAdm : IsWeakAdmissible kNeg kPos) {x : ℝ} (hx : x ∈ Icc 0 1) :
    ∃ ω ∈ omegaSpace kNeg kPos, x ∈ Icc (dlmL kNeg kPos ω) (dlmR kNeg kPos ω) := by
  classical
  obtain ⟨hw_pos, _, _⟩ := dlmWeight_spec hAdm
  let S : Set (ℕ → Sym) := {ω ∈ omegaSpace kNeg kPos | x ≤ dlmR kNeg kPos ω}
  have hS_closed : IsClosed S := by
    have heq : {ω : ℕ → Sym | x ≤ dlmR kNeg kPos ω} = {ω | dlmR kNeg kPos ω < x}ᶜ := by
      ext ω; simp [Set.mem_ofPred_eq]
    exact (isClosed_omegaSpace kNeg kPos).inter (heq ▸ (isOpen_dlmR_lt hAdm x).isClosed_compl)
  have hS_ne : S.Nonempty :=
    ⟨eOne, eOne_mem_omegaSpace kNeg kPos, by rw [dlmR_eOne hAdm]; exact hx.2⟩
  obtain ⟨ω, ⟨hωΩ, hxR⟩, hmin⟩ := exists_altMin_of_isClosed_nonempty hS_closed hS_ne
  refine ⟨ω, hωΩ, ?_, hxR⟩
  by_contra hlt
  rw [not_le] at hlt
  have hhas := (summable_dlmWeight_ite hAdm (fun d ↦ altLt d.1 ω)).hasSum
  have hev : ∀ᶠ F : Finset (dlmDenseSet kNeg kPos) in atTop,
      x < ∑ d ∈ F, if altLt d.1 ω then dlmWeight d else 0 :=
    hhas.eventually (Ioi_mem_nhds hlt)
  obtain ⟨F, hF⟩ := hev.exists
  let F' := F.filter fun d ↦ altLt d.1 ω
  have hF'_sum : (∑ d ∈ F, if altLt d.1 ω then dlmWeight d else 0) = ∑ d ∈ F', dlmWeight d := by
    rw [Finset.sum_filter]
  rw [hF'_sum] at hF
  have hF'_ne : F'.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hF
    linarith [hx.1]
  have hex_max : ∀ (s : Finset (dlmDenseSet kNeg kPos)), s.Nonempty →
      ∃ d_max ∈ s, ∀ d ∈ s, altLe d.1 d_max.1 := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a =>
      exact ⟨a, Finset.mem_singleton_self a, fun d hd ↦
        Finset.mem_singleton.mp hd ▸ altLe_refl a.1⟩
    | cons a t _ _ ih =>
      obtain ⟨m, hmt, hm⟩ := ih
      rcases altLe_total a.1 m.1 with ham | hma
      · exact ⟨m, Finset.mem_cons_of_mem hmt, fun d hd ↦
          (Finset.mem_cons.mp hd).elim (fun e ↦ e ▸ ham) (hm d)⟩
      · exact ⟨a, Finset.mem_cons_self a t, fun d hd ↦
          (Finset.mem_cons.mp hd).elim (fun e ↦ e ▸ altLe_refl a.1)
            fun hdt ↦ altLe_trans (hm d hdt) hma⟩
  obtain ⟨d_max, hd_max, hle_max⟩ := hex_max F' hF'_ne
  have hsum_le : ∑ d ∈ F', dlmWeight d ≤ dlmR kNeg kPos d_max.1 := by
    have hsumR := summable_dlmWeight_ite hAdm (fun d ↦ altLe d.1 d_max.1)
    have hsub : ∑ d ∈ F', dlmWeight d =
        ∑ d ∈ F', if altLe d.1 d_max.1 then dlmWeight d else 0 :=
      Finset.sum_congr rfl fun d hd ↦ by simp [hle_max d hd]
    rw [hsub]
    exact hsumR.sum_le_tsum F'
      (fun d _ ↦ by split_ifs <;> [exact (hw_pos d).le; exact le_rfl])
  have hd_mem_S : d_max.1 ∈ S := ⟨d_max.2.1, hF.le.trans hsum_le⟩
  have hlt_max : altLt d_max.1 ω := (Finset.mem_filter.mp hd_max).2
  exact altLt_irrefl ω (altLt_of_altLe_of_altLt (hmin d_max.1 hd_mem_S) hlt_max)

private noncomputable def dlmPiece (kNeg kPos ω : ℕ → Sym) (x : ℝ) : ℝ :=
  if dlmL kNeg kPos ω < dlmR kNeg kPos ω then
    dlmR kNeg kPos (shift 1 ω) -
      (x - dlmL kNeg kPos ω) / (dlmR kNeg kPos ω - dlmL kNeg kPos ω) *
        (dlmR kNeg kPos (shift 1 ω) - dlmL kNeg kPos (shift 1 ω))
  else
    dlmL kNeg kPos (shift 1 ω)

private theorem dlmPiece_dlmL {kNeg kPos : ℕ → Sym} (hAdm : IsWeakAdmissible kNeg kPos)
    {ω : ℕ → Sym} (hω : ω ∈ omegaSpace kNeg kPos) :
    dlmPiece kNeg kPos ω (dlmL kNeg kPos ω) = dlmR kNeg kPos (shift 1 ω) := by
  unfold dlmPiece
  split_ifs with hlt
  · ring
  · have hnotD : ω ∉ dlmDenseSet kNeg kPos := fun hD ↦ hlt ((dlmR_sub_dlmL hAdm).1 hD)
    have hnotD1 : shift 1 ω ∉ dlmDenseSet kNeg kPos :=
      (mem_dlmDenseSet_iff_shift_one hω).not.mp hnotD
    exact (dlmR_sub_dlmL hAdm).2 hnotD1

private theorem dlmPiece_dlmR {kNeg kPos : ℕ → Sym} {ω : ℕ → Sym} :
    dlmPiece kNeg kPos ω (dlmR kNeg kPos ω) = dlmL kNeg kPos (shift 1 ω) := by
  unfold dlmPiece
  split_ifs with hlt
  · have hne : dlmR kNeg kPos ω - dlmL kNeg kPos ω ≠ 0 := sub_ne_zero.mpr hlt.ne'
    rw [div_self hne]; ring
  · rfl

private theorem dlmPiece_strictAnti {kNeg kPos : ℕ → Sym} (hAdm : IsWeakAdmissible kNeg kPos)
    {ω : ℕ → Sym} (hω : ω ∈ omegaSpace kNeg kPos) {x y : ℝ}
    (hx : dlmL kNeg kPos ω ≤ x) (hxy : x < y) (hy : y ≤ dlmR kNeg kPos ω) :
    dlmPiece kNeg kPos ω y < dlmPiece kNeg kPos ω x := by
  have hLR : dlmL kNeg kPos ω < dlmR kNeg kPos ω := hx.trans_lt (hxy.trans_le hy)
  have hD : ω ∈ dlmDenseSet kNeg kPos := by
    by_contra hnot
    exact hLR.ne ((dlmR_sub_dlmL hAdm).2 hnot)
  have hD1 : shift 1 ω ∈ dlmDenseSet kNeg kPos := (mem_dlmDenseSet_iff_shift_one hω).mp hD
  have hLR1 : dlmL kNeg kPos (shift 1 ω) < dlmR kNeg kPos (shift 1 ω) :=
    (dlmR_sub_dlmL hAdm).1 hD1
  unfold dlmPiece
  rw [ite_eq_left hLR, ite_eq_left hLR]
  have hpos1 : 0 < dlmR kNeg kPos ω - dlmL kNeg kPos ω := sub_pos.mpr hLR
  have hpos2 : 0 < dlmR kNeg kPos (shift 1 ω) - dlmL kNeg kPos (shift 1 ω) := sub_pos.mpr hLR1
  have hdiv : (x - dlmL kNeg kPos ω) / (dlmR kNeg kPos ω - dlmL kNeg kPos ω) <
      (y - dlmL kNeg kPos ω) / (dlmR kNeg kPos ω - dlmL kNeg kPos ω) :=
    div_lt_div_of_pos_right (by linarith) hpos1
  nlinarith [mul_lt_mul_of_pos_right hdiv hpos2]

private theorem dlmPiece_mem_Icc {kNeg kPos : ℕ → Sym} (hAdm : IsWeakAdmissible kNeg kPos)
    {ω : ℕ → Sym} (hω : ω ∈ omegaSpace kNeg kPos) {x : ℝ}
    (hx : x ∈ Icc (dlmL kNeg kPos ω) (dlmR kNeg kPos ω)) :
    dlmPiece kNeg kPos ω x ∈
      Icc (dlmL kNeg kPos (shift 1 ω)) (dlmR kNeg kPos (shift 1 ω)) := by
  refine ⟨?_, ?_⟩
  · rcases hx.2.eq_or_lt with rfl | hlt
    · rw [dlmPiece_dlmR]
    · rw [← dlmPiece_dlmR]
      exact (dlmPiece_strictAnti hAdm hω hx.1 hlt le_rfl).le
  · rcases hx.1.eq_or_lt with h | hlt
    · rw [← h, dlmPiece_dlmL hAdm hω]
    · rw [← dlmPiece_dlmL hAdm hω]
      exact (dlmPiece_strictAnti hAdm hω le_rfl hlt hx.2).le

private theorem dlmPiece_mem_Ioo {kNeg kPos : ℕ → Sym} (hAdm : IsWeakAdmissible kNeg kPos)
    {ω : ℕ → Sym} (hω : ω ∈ omegaSpace kNeg kPos) {x : ℝ}
    (hx : x ∈ Ioo (dlmL kNeg kPos ω) (dlmR kNeg kPos ω)) :
    dlmPiece kNeg kPos ω x ∈
      Ioo (dlmL kNeg kPos (shift 1 ω)) (dlmR kNeg kPos (shift 1 ω)) :=
  ⟨dlmPiece_dlmR (kNeg := kNeg) (kPos := kPos) (ω := ω) ▸
      dlmPiece_strictAnti hAdm hω hx.1.le hx.2 le_rfl,
    dlmPiece_dlmL hAdm hω ▸ dlmPiece_strictAnti hAdm hω le_rfl hx.1 hx.2.le⟩

private theorem adjacent_shift_of_same_head {kNeg kPos ω ν : ℕ → Sym}
    (hkNeg0 : kNeg 0 = .one) (hkPos0 : kPos 0 = .two)
    (hω : ω ∈ omegaSpace kNeg kPos) (hν : ν ∈ omegaSpace kNeg kPos)
    (hsame : ω 0 = ν 0) (hων : altLt ω ν) :
    altLt (shift 1 ν) (shift 1 ω) ∧
      ((¬ ∃ z ∈ omegaSpace kNeg kPos, altLt ω z ∧ altLt z ν) ↔
        (¬ ∃ η ∈ omegaSpace kNeg kPos, altLt (shift 1 ν) η ∧ altLt η (shift 1 ω))) := by
  have hlt1 : altLt (shift 1 ν) (shift 1 ω) := by
    have hlt' := hων
    rw [← consSym_head_shift_one ω, ← consSym_head_shift_one ν, ← hsame, altLt_consSym_iff] at hlt'
    exact hlt'
  refine ⟨hlt1, ⟨fun hadj ⟨η, hηΩ, h1, h2⟩ ↦ ?_, fun hadj1 ⟨z, hzΩ, h1, h2⟩ ↦ ?_⟩⟩
  · let z := consSym (ω 0) η
    have hz_gt : altLt ω z := by
      conv_lhs => rw [← consSym_head_shift_one ω]
      exact (altLt_consSym_iff (ω 0) (shift 1 ω) η).mpr h2
    have hz_lt : altLt z ν := by
      conv_rhs => rw [← consSym_head_shift_one ν, ← hsame]
      exact (altLt_consSym_iff (ω 0) η (shift 1 ν)).mpr h1
    have hzΩ : z ∈ omegaSpace kNeg kPos := by
      rcases Sym.eq_one_or_eq_two (ω 0) with h0 | h0
      · dsimp [z]; rw [h0, consSym_one_mem_omegaSpace_iff hkNeg0 hkPos0]
        have hν_cons : consSym .one (shift 1 ν) ∈ omegaSpace kNeg kPos := by
          rwa [← h0, hsame, consSym_head_shift_one]
        have hν_ge := (consSym_one_mem_omegaSpace_iff hkNeg0 hkPos0 (shift 1 ν)).mp hν_cons
        exact ⟨hηΩ, altLe_of_altLt (altLt_of_altLe_of_altLt hν_ge.2 h1)⟩
      · dsimp [z]; rw [h0, consSym_two_mem_omegaSpace_iff hkNeg0 hkPos0]
        have hω_cons : consSym .two (shift 1 ω) ∈ omegaSpace kNeg kPos := by
          rwa [← h0, consSym_head_shift_one]
        have hω_le := (consSym_two_mem_omegaSpace_iff hkNeg0 hkPos0 (shift 1 ω)).mp hω_cons
        exact ⟨hηΩ, altLe_of_altLt (altLt_of_altLt_of_altLe h2 hω_le.2)⟩
    exact hadj ⟨z, hzΩ, hz_gt, hz_lt⟩
  · have hz0 : z 0 = ω 0 :=
      congr_fun (prefixWord_eq_of_altLe_of_prefixWord_eq
        (altLe_of_altLt h1) (altLe_of_altLt h2)
        (prefixWord_eq_iff.mpr fun j hj ↦ by interval_cases j; exact hsame)) ⟨0, Nat.zero_lt_one⟩
    have hgt1 : altLt (shift 1 z) (shift 1 ω) := by
      rw [← consSym_head_shift_one ω, ← consSym_head_shift_one z, hz0, altLt_consSym_iff] at h1
      exact h1
    have hlt2 : altLt (shift 1 ν) (shift 1 z) := by
      rw [← consSym_head_shift_one z, ← consSym_head_shift_one ν, hz0, ← hsame,
        altLt_consSym_iff] at h2
      exact h2
    exact hadj1 ⟨shift 1 z, mapsTo_shift_omegaSpace kNeg kPos 1 hzΩ, hlt2, hgt1⟩

private theorem dlmPiece_eq_of_same_head {kNeg kPos ω ν : ℕ → Sym}
    (hkNeg0 : kNeg 0 = .one) (hkPos0 : kPos 0 = .two) (hAdm : IsWeakAdmissible kNeg kPos)
    (hω : ω ∈ omegaSpace kNeg kPos) (hν : ν ∈ omegaSpace kNeg kPos)
    (hsame : ω 0 = ν 0) {x : ℝ}
    (hxω : x ∈ Icc (dlmL kNeg kPos ω) (dlmR kNeg kPos ω))
    (hxν : x ∈ Icc (dlmL kNeg kPos ν) (dlmR kNeg kPos ν)) :
    dlmPiece kNeg kPos ω x = dlmPiece kNeg kPos ν x := by
  have key : ∀ {a b : ℕ → Sym}, a ∈ omegaSpace kNeg kPos → b ∈ omegaSpace kNeg kPos →
      a 0 = b 0 → altLt a b →
      x ∈ Icc (dlmL kNeg kPos a) (dlmR kNeg kPos a) →
      x ∈ Icc (dlmL kNeg kPos b) (dlmR kNeg kPos b) →
      dlmPiece kNeg kPos a x = dlmPiece kNeg kPos b x := by
    intro a b ha hb hab0 hab hxa hxb
    obtain ⟨hRL_le, hRL_iff⟩ := dlmR_le_dlmL_of_altLt hAdm hab
    have hx_eq_R : x = dlmR kNeg kPos a := le_antisymm hxa.2 (hRL_le.trans hxb.1)
    have hx_eq_L : x = dlmL kNeg kPos b := le_antisymm (hx_eq_R ▸ hRL_le) hxb.1
    have hadj : ¬ ∃ z ∈ omegaSpace kNeg kPos, altLt a z ∧ altLt z b :=
      hRL_iff.mp (hx_eq_R.symm.trans hx_eq_L)
    obtain ⟨hlt1, hadj_iff⟩ := adjacent_shift_of_same_head hkNeg0 hkPos0 ha hb hab0 hab
    have hRL1_eq : dlmR kNeg kPos (shift 1 b) = dlmL kNeg kPos (shift 1 a) :=
      (dlmR_le_dlmL_of_altLt hAdm hlt1).2.mpr (hadj_iff.mp hadj)
    rw [hx_eq_R, dlmPiece_dlmR, ← hRL1_eq, ← hx_eq_R, hx_eq_L, dlmPiece_dlmL hAdm hb]
  rcases altLt_trichotomous ω ν with rfl | hων | hνω
  · rfl
  · exact key hω hν hsame hων hxω hxν
  · exact (key hν hω hsame.symm hνω hxν hxω).symm

/-- General decreasing Lorenz map realization: every weak-admissible pair
$(k_-, k_+) \in 1\{1, 2\}^{\mathbb{N}} \times 2\{1, 2\}^{\mathbb{N}}$ satisfying the strict jump
ordering $\sigma(k_-) \prec \sigma(k_+)$ is realized as the kneading pair of some decreasing Lorenz
map $g$ with critical point $c \in (0, 1)$ and $\Omega(g) = \Omega(k_-, k_+)$. -/
theorem exists_dlm_of_isWeakAdmissible {kNeg kPos : ℕ → Sym}
    (hkNeg0 : kNeg 0 = .one) (hkPos0 : kPos 0 = .two)
    (hAdm : IsWeakAdmissible kNeg kPos) (hJump : altLt (shift 1 kNeg) (shift 1 kPos)) :
    ∃ (g : ℝ → ℝ) (c : ℝ),
      IsDecreasingLorenzMap g c ∧
        kneadingNeg g c = kNeg ∧
        kneadingPos g c = kPos ∧
        kneadingSpace g c = omegaSpace kNeg kPos := by
  classical
  let L := dlmL kNeg kPos
  let R := dlmR kNeg kPos
  let c := R kNeg
  have hkNeg_D : kNeg ∈ dlmDenseSet kNeg kPos :=
    subset_dlmDenseSet_of_seed hAdm (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
  have hkPos_D : kPos ∈ dlmDenseSet kNeg kPos :=
    subset_dlmDenseSet_of_seed hAdm (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
  have hkNeg_lt_kPos : altLt kNeg kPos := altLt_of_head_one_two hkNeg0 hkPos0
  have hc_eq_LkPos : c = L kPos :=
    (dlmR_le_dlmL_of_altLt hAdm hkNeg_lt_kPos).2.mpr fun ⟨z, hzΩ, h1, h2⟩ ↦
      hzΩ 0 ⟨by simpa using h1, by simpa using h2⟩
  have hLkNeg_lt_c : L kNeg < c := (dlmR_sub_dlmL hAdm).1 hkNeg_D
  have hc_lt_RkPos : c < R kPos := hc_eq_LkPos ▸ (dlmR_sub_dlmL hAdm).1 hkPos_D
  have hc_pos : 0 < c := (dlmL_nonneg hAdm kNeg).trans_lt hLkNeg_lt_c
  have hc_lt_one : c < 1 := hc_lt_RkPos.trans_le (dlmR_le_one hAdm kPos)
  have hR_le_c_of_one : ∀ {ω : ℕ → Sym}, ω ∈ omegaSpace kNeg kPos → ω 0 = .one → R ω ≤ c := by
    intro ω hω h0
    have hle : altLe ω kNeg := not_altLt_iff_altLe.mp fun hgt ↦
      hω 0 ⟨by simpa using hgt, by simpa using altLt_of_head_one_two h0 hkPos0⟩
    rcases hle with rfl | hlt
    · exact le_rfl
    · exact ((dlmR_le_dlmL_of_altLt hAdm hlt).1).trans hLkNeg_lt_c.le
  have hc_le_L_of_two : ∀ {ω : ℕ → Sym}, ω ∈ omegaSpace kNeg kPos → ω 0 = .two → c ≤ L ω := by
    intro ω hω h0
    have hle : altLe kPos ω := not_altLt_iff_altLe.mp fun hlt ↦
      hω 0 ⟨by simpa using altLt_of_head_one_two hkNeg0 h0, by simpa using hlt⟩
    rcases hle with rfl | hgt
    · exact hc_eq_LkPos.le
    · exact hc_lt_RkPos.le.trans (dlmR_le_dlmL_of_altLt hAdm hgt).1
  let sel : ℝ → ℕ → Sym := fun x ↦
    if hx : x ∈ Icc 0 1 then (exists_omega_mem_dlmIcc hAdm hx).choose else eZero
  have hsel_spec : ∀ {x : ℝ} (hx : x ∈ Icc 0 1),
      sel x ∈ omegaSpace kNeg kPos ∧ x ∈ Icc (L (sel x)) (R (sel x)) := fun hx ↦ by
    dsimp [sel, L, R]; rw [dite_eq_left hx]; exact (exists_omega_mem_dlmIcc hAdm hx).choose_spec
  let G₁ : ℝ → ℝ := fun x ↦
    if x = c then L (shift 1 kNeg)
    else if x ∈ Ico 0 c then dlmPiece kNeg kPos (sel x) x
    else 1
  let G₂ : ℝ → ℝ := fun x ↦
    if x = c then R (shift 1 kPos)
    else if x ∈ Ioc c 1 then dlmPiece kNeg kPos (sel x) x
    else 0
  let g : ℝ → ℝ := fun x ↦
    if x < 0 then 1
    else if x < c then G₁ x
    else if x = c then c
    else if x ≤ 1 then G₂ x
    else 0
  have hG₁_eval : ∀ {ω : ℕ → Sym}, ω ∈ omegaSpace kNeg kPos → ω 0 = .one →
      ∀ {x : ℝ}, x ∈ Icc (L ω) (R ω) → G₁ x = dlmPiece kNeg kPos ω x := by
    intro ω hω h0 x hx
    have hx0 : 0 ≤ x := (dlmL_nonneg hAdm ω).trans hx.1
    have hxc : x ≤ c := hx.2.trans (hR_le_c_of_one hω h0)
    rcases hxc.eq_or_lt with rfl | hlt_c
    · dsimp [G₁]; rw [ite_eq_left rfl]
      have hω_eq : ω = kNeg := by
        by_contra hne
        have hlt_k : altLt ω kNeg := altLt_iff_altLe_and_ne.mpr
          ⟨not_altLt_iff_altLe.mp fun hgt ↦
            hω 0 ⟨by simpa using hgt, by simpa using altLt_of_head_one_two h0 hkPos0⟩, hne⟩
        linarith [(dlmR_le_dlmL_of_altLt hAdm hlt_k).1, hx.2]
      rw [hω_eq]
      exact (dlmPiece_dlmR (kNeg := kNeg) (kPos := kPos) (ω := kNeg)).symm
    · have hxIcc : x ∈ Icc 0 1 := ⟨hx0, hlt_c.le.trans hc_lt_one.le⟩
      obtain ⟨hsΩ, hsIcc⟩ := hsel_spec hxIcc
      have hs0 : sel x 0 = .one := by
        rcases Sym.eq_one_or_eq_two (sel x 0) with h1 | h2
        · exact h1
        · linarith [hc_le_L_of_two hsΩ h2, hsIcc.1]
      dsimp [G₁]
      rw [ite_eq_right hlt_c.ne, ite_eq_left ⟨hx0, hlt_c⟩]
      exact dlmPiece_eq_of_same_head hkNeg0 hkPos0 hAdm hsΩ hω (hs0.trans h0.symm) hsIcc hx
  have hG₂_eval : ∀ {ω : ℕ → Sym}, ω ∈ omegaSpace kNeg kPos → ω 0 = .two →
      ∀ {x : ℝ}, x ∈ Icc (L ω) (R ω) → G₂ x = dlmPiece kNeg kPos ω x := by
    intro ω hω h0 x hx
    have hcx : c ≤ x := (hc_le_L_of_two hω h0).trans hx.1
    have hx1 : x ≤ 1 := hx.2.trans (dlmR_le_one hAdm ω)
    rcases hcx.eq_or_lt with hce | hgt_c
    · subst hce; dsimp [G₂]; rw [ite_eq_left rfl]
      have hω_eq : ω = kPos := by
        by_contra hne
        have hgt_k : altLt kPos ω := altLt_iff_altLe_and_ne.mpr
          ⟨not_altLt_iff_altLe.mp fun hlt ↦
            hω 0 ⟨by simpa using altLt_of_head_one_two hkNeg0 h0, by simpa using hlt⟩,
            Ne.symm hne⟩
        linarith [(dlmR_le_dlmL_of_altLt hAdm hgt_k).1, hx.1]
      rw [hω_eq, hc_eq_LkPos]
      exact (dlmPiece_dlmL hAdm hAdm.2).symm
    · have hxIcc : x ∈ Icc 0 1 := ⟨hc_pos.le.trans hgt_c.le, hx1⟩
      obtain ⟨hsΩ, hsIcc⟩ := hsel_spec hxIcc
      have hs0 : sel x 0 = .two := by
        rcases Sym.eq_one_or_eq_two (sel x 0) with h1 | h2
        · linarith [hR_le_c_of_one hsΩ h1, hsIcc.2]
        · exact h2
      dsimp [G₂]
      rw [ite_eq_right hgt_c.ne', ite_eq_left ⟨hgt_c, hx1⟩]
      exact dlmPiece_eq_of_same_head hkNeg0 hkPos0 hAdm hsΩ hω (hs0.trans h0.symm) hsIcc hx
  have hG₁_zero : G₁ 0 = 1 := by
    have h0_mem : (0 : ℝ) ∈ Icc (L eZero) (R eZero) :=
      ⟨by simp [L, dlmL_eZero], dlmL_eZero (kNeg := kNeg) (kPos := kPos) ▸ dlmL_le_dlmR hAdm eZero⟩
    rw [hG₁_eval (eZero_mem_omegaSpace kNeg kPos) eZero_zero h0_mem,
      ← dlmL_eZero (kNeg := kNeg) (kPos := kPos), dlmPiece_dlmL hAdm (eZero_mem_omegaSpace _ _),
      shift_one_eZero, dlmR_eOne hAdm]
  have hG₁_c : G₁ c = L (shift 1 kNeg) := by dsimp [G₁]; rw [ite_eq_left rfl]
  have hG₂_c : G₂ c = R (shift 1 kPos) := by dsimp [G₂]; rw [ite_eq_left rfl]
  have hG₂_one : G₂ 1 = 0 := by
    have h1_mem : (1 : ℝ) ∈ Icc (L eOne) (R eOne) :=
      ⟨dlmR_eOne hAdm ▸ dlmL_le_dlmR hAdm eOne, (dlmR_eOne hAdm).symm.le⟩
    rw [hG₂_eval (eOne_mem_omegaSpace kNeg kPos) eOne_zero h1_mem,
      ← dlmR_eOne hAdm, dlmPiece_dlmR, shift_one_eOne, dlmL_eZero]
  have hex_left_label : ∀ {x : ℝ}, x ∈ Icc 0 c →
      ∃ ω ∈ omegaSpace kNeg kPos, ω 0 = .one ∧ x ∈ Icc (L ω) (R ω) := by
    intro x hx
    rcases hx.2.eq_or_lt with rfl | hlt_c
    · exact ⟨kNeg, hAdm.1, hkNeg0, hLkNeg_lt_c.le, le_rfl⟩
    · obtain ⟨hsΩ, hsIcc⟩ := hsel_spec ⟨hx.1, hlt_c.le.trans hc_lt_one.le⟩
      have hs0 : sel x 0 = .one := by
        rcases Sym.eq_one_or_eq_two (sel x 0) with h1 | h2
        · exact h1
        · linarith [hc_le_L_of_two hsΩ h2, hsIcc.1]
      exact ⟨sel x, hsΩ, hs0, hsIcc⟩
  have hex_right_label : ∀ {x : ℝ}, x ∈ Icc c 1 →
      ∃ ω ∈ omegaSpace kNeg kPos, ω 0 = .two ∧ x ∈ Icc (L ω) (R ω) := by
    intro x hx
    rcases hx.1.eq_or_lt with hce | hgt_c
    · subst hce; exact ⟨kPos, hAdm.2, hkPos0, hc_eq_LkPos.ge, hc_lt_RkPos.le⟩
    · obtain ⟨hsΩ, hsIcc⟩ := hsel_spec ⟨hc_pos.le.trans hgt_c.le, hx.2⟩
      have hs0 : sel x 0 = .two := by
        rcases Sym.eq_one_or_eq_two (sel x 0) with h1 | h2
        · linarith [hR_le_c_of_one hsΩ h1, hsIcc.2]
        · exact h2
      exact ⟨sel x, hsΩ, hs0, hsIcc⟩
  have hanti_branch : ∀ {ω ν : ℕ → Sym} {x y : ℝ},
      ω ∈ omegaSpace kNeg kPos → ν ∈ omegaSpace kNeg kPos → ω 0 = ν 0 →
      x ∈ Icc (L ω) (R ω) → y ∈ Icc (L ν) (R ν) → x < y →
      dlmPiece kNeg kPos ν y < dlmPiece kNeg kPos ω x := by
    intro ω ν x y hω hν hsame hx hy hxy
    rcases altLt_trichotomous ω ν with rfl | hων | hνω
    · exact dlmPiece_strictAnti hAdm hω hx.1 hxy hy.2
    · obtain ⟨hRL, hRL_iff⟩ := dlmR_le_dlmL_of_altLt hAdm hων
      obtain ⟨hlt1, hadj_iff⟩ := adjacent_shift_of_same_head hkNeg0 hkPos0 hω hν hsame hων
      obtain ⟨hRL1, hRL1_iff⟩ := dlmR_le_dlmL_of_altLt hAdm hlt1
      have hy_le : dlmPiece kNeg kPos ν y ≤ R (shift 1 ν) := (dlmPiece_mem_Icc hAdm hν hy).2
      have hx_ge : L (shift 1 ω) ≤ dlmPiece kNeg kPos ω x := (dlmPiece_mem_Icc hAdm hω hx).1
      refine lt_of_le_of_ne (hy_le.trans (hRL1.trans hx_ge)) fun heq ↦ ?_
      have hRL1_eq : R (shift 1 ν) = L (shift 1 ω) :=
        le_antisymm hRL1 (hx_ge.trans (heq ▸ hy_le))
      have hadj : ¬ ∃ z ∈ omegaSpace kNeg kPos, altLt ω z ∧ altLt z ν :=
        hadj_iff.mpr (hRL1_iff.mp hRL1_eq)
      have hRL_eq : R ω = L ν := hRL_iff.mpr hadj
      rcases hx.2.eq_or_lt with hxr | hxr_lt
      · rcases hy.1.eq_or_lt with hyl | hyl_gt
        · linarith
        · have hlt_y := dlmPiece_strictAnti hAdm hν le_rfl hyl_gt hy.2
          rw [dlmPiece_dlmL hAdm hν] at hlt_y; linarith
      · have hlt_x := dlmPiece_strictAnti hAdm hω hx.1 hxr_lt le_rfl
        rw [dlmPiece_dlmR] at hlt_x; linarith
    · linarith [(dlmR_le_dlmL_of_altLt hAdm hνω).1, hx.1, hy.2]
  have hG₁_anti : StrictAntiOn G₁ (Icc 0 c) := by
    intro x hx y hy hxy
    obtain ⟨ω, hω, hω0, hxω⟩ := hex_left_label hx
    obtain ⟨ν, hν, hν0, hyν⟩ := hex_left_label hy
    rw [hG₁_eval hω hω0 hxω, hG₁_eval hν hν0 hyν]
    exact hanti_branch hω hν (hω0.trans hν0.symm) hxω hyν hxy
  have hG₂_anti : StrictAntiOn G₂ (Icc c 1) := by
    intro x hx y hy hxy
    obtain ⟨ω, hω, hω0, hxω⟩ := hex_right_label hx
    obtain ⟨ν, hν, hν0, hyν⟩ := hex_right_label hy
    rw [hG₂_eval hω hω0 hxω, hG₂_eval hν hν0 hyν]
    exact hanti_branch hω hν (hω0.trans hν0.symm) hxω hyν hxy
  have hpiece_surj : ∀ {ω : ℕ → Sym}, ω ∈ omegaSpace kNeg kPos →
      ∀ {z : ℝ}, z ∈ Icc (L (shift 1 ω)) (R (shift 1 ω)) →
        ∃ x ∈ Icc (L ω) (R ω), dlmPiece kNeg kPos ω x = z := by
    intro ω hω z hz
    by_cases hLR : L ω < R ω
    · have hLR1 : L (shift 1 ω) < R (shift 1 ω) :=
        (dlmR_sub_dlmL hAdm).1
          ((mem_dlmDenseSet_iff_shift_one hω).mp
            (by by_contra hn; exact hLR.ne ((dlmR_sub_dlmL hAdm).2 hn)))
      let t := (R (shift 1 ω) - z) / (R (shift 1 ω) - L (shift 1 ω))
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hz.2) (sub_pos.mpr hLR1).le
      have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hLR1)).mpr (by linarith [hz.1])
      let x := L ω + t * (R ω - L ω)
      refine ⟨x, ⟨by dsimp [x]; nlinarith, by dsimp [x]; nlinarith⟩, ?_⟩
      dsimp [dlmPiece]
      rw [ite_eq_left hLR]
      have hne1 : R ω - L ω ≠ 0 := (sub_pos.mpr hLR).ne'
      have hne2 : R (shift 1 ω) - L (shift 1 ω) ≠ 0 := (sub_pos.mpr hLR1).ne'
      dsimp [L, R] at hne1 hne2
      dsimp [x, t, L, R]; field_simp; ring
    · have heq : L ω = R ω := le_antisymm (dlmL_le_dlmR hAdm ω) (not_lt.mp hLR)
      have hnotD : ω ∉ dlmDenseSet kNeg kPos := fun hD ↦ hLR ((dlmR_sub_dlmL hAdm).1 hD)
      have heq1 : L (shift 1 ω) = R (shift 1 ω) :=
        (dlmR_sub_dlmL hAdm).2 ((mem_dlmDenseSet_iff_shift_one hω).not.mp hnotD)
      refine ⟨L ω, ⟨le_rfl, heq.le⟩, ?_⟩
      rw [dlmPiece_dlmL hAdm hω]; linarith [hz.1, hz.2]
  have hG₁_surj : G₁ '' Icc 0 c = Icc (G₁ c) (G₁ 0) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨hG₁_anti.antitoneOn hx ⟨hc_pos.le, le_rfl⟩ hx.2,
        hG₁_anti.antitoneOn ⟨le_rfl, hc_pos.le⟩ hx hx.1⟩
    · rw [hG₁_c, hG₁_zero]
      intro z hz
      rcases hz.1.eq_or_lt with hzc | hzc_gt
      · exact ⟨c, ⟨hc_pos.le, le_rfl⟩, hG₁_c.trans hzc⟩
      · obtain ⟨η, hηΩ, hzη⟩ :=
          exists_omega_mem_dlmIcc hAdm ⟨(dlmL_nonneg hAdm _).trans hz.1, hz.2⟩
        have hle_η : altLe (shift 1 kNeg) η := not_altLt_iff_altLe.mp fun hlt ↦ by
          linarith [(dlmR_le_dlmL_of_altLt hAdm hlt).1, hzη.2]
        let ω := consSym .one η
        have hωΩ : ω ∈ omegaSpace kNeg kPos :=
          (consSym_one_mem_omegaSpace_iff hkNeg0 hkPos0 η).mpr ⟨hηΩ, hle_η⟩
        obtain ⟨x, hxω, hpx⟩ := hpiece_surj hωΩ (by simpa [ω, shift_one_consSym] using hzη)
        exact ⟨x, ⟨(dlmL_nonneg hAdm ω).trans hxω.1,
          hxω.2.trans (hR_le_c_of_one hωΩ (consSym_zero .one η))⟩,
          (hG₁_eval hωΩ (consSym_zero .one η) hxω).trans hpx⟩
  have hG₂_surj : G₂ '' Icc c 1 = Icc (G₂ 1) (G₂ c) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨hG₂_anti.antitoneOn hx ⟨hc_lt_one.le, le_rfl⟩ hx.2,
        hG₂_anti.antitoneOn ⟨le_rfl, hc_lt_one.le⟩ hx hx.1⟩
    · rw [hG₂_one, hG₂_c]
      intro z hz
      rcases hz.2.eq_or_lt with hzc | hzc_lt
      · exact ⟨c, ⟨le_rfl, hc_lt_one.le⟩, hzc ▸ hG₂_c⟩
      · obtain ⟨η, hηΩ, hzη⟩ :=
          exists_omega_mem_dlmIcc hAdm ⟨hz.1, hz.2.trans (dlmR_le_one hAdm _)⟩
        have hle_η : altLe η (shift 1 kPos) := not_altLt_iff_altLe.mp fun hgt ↦ by
          linarith [(dlmR_le_dlmL_of_altLt hAdm hgt).1, hzη.1]
        let ω := consSym .two η
        have hωΩ : ω ∈ omegaSpace kNeg kPos :=
          (consSym_two_mem_omegaSpace_iff hkNeg0 hkPos0 η).mpr ⟨hηΩ, hle_η⟩
        obtain ⟨x, hxω, hpx⟩ := hpiece_surj hωΩ (by simpa [ω, shift_one_consSym] using hzη)
        exact ⟨x, ⟨(hc_le_L_of_two hωΩ (consSym_zero .two η)).trans hxω.1,
          hxω.2.trans (dlmR_le_one hAdm ω)⟩,
          (hG₂_eval hωΩ (consSym_zero .two η) hxω).trans hpx⟩
  have hG₁_cont : ContinuousOn G₁ (Icc 0 c) :=
    continuousOn_Icc_of_strictAntiOn_surj hc_pos hG₁_anti hG₁_surj
  have hG₂_cont : ContinuousOn G₂ (Icc c 1) :=
    continuousOn_Icc_of_strictAntiOn_surj hc_lt_one hG₂_anti hG₂_surj
  have hg_left : EqOn g G₁ (Ico 0 c) := fun x hx ↦ by
    dsimp [g]; rw [ite_eq_right (not_lt_of_ge hx.1), ite_eq_left hx.2]
  have hg_right : EqOn g G₂ (Ioc c 1) := fun x hx ↦ by
    have hx_nlt0 : ¬ x < 0 := not_lt_of_ge (hc_pos.le.trans hx.1.le)
    dsimp [g]
    rw [ite_eq_right hx_nlt0, ite_eq_right (not_lt_of_gt hx.1),
      ite_eq_right hx.1.ne', ite_eq_left hx.2]
  have hlimL : limLeft g c = L (shift 1 kNeg) := by
    rw [limLeft_def]
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hdist⟩ :=
        Metric.continuousWithinAt_iff.mp (hG₁_cont c ⟨hc_pos.le, le_rfl⟩) ε hε
      let x := max 0 (c - δ / 2)
      have hx : x ∈ Ico 0 c := ⟨le_max_left _ _, max_lt hc_pos (by linarith)⟩
      have hx_dist : dist x c < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2)]
        linarith [le_max_right 0 (c - δ / 2)]
      have hgx : g x < L (shift 1 kNeg) + ε := by
        have hb := hdist ⟨hx.1, hx.2.le⟩ hx_dist
        rw [← hg_left hx, hG₁_c, Real.dist_eq, abs_sub_lt_iff] at hb
        linarith [hb.1]
      have hle := csInf_le ⟨0, by
        rintro _ ⟨y, hy, rfl⟩
        rw [hg_left hy]
        exact (dlmL_nonneg hAdm _).trans
          (hG₁_c ▸ hG₁_anti.antitoneOn ⟨hy.1, hy.2.le⟩ ⟨hc_pos.le, le_rfl⟩ hy.2.le)⟩
        (mem_image_of_mem g hx)
      linarith
    · refine le_csInf ⟨g 0, mem_image_of_mem g ⟨le_rfl, hc_pos⟩⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [hg_left hx, ← hG₁_c]
      exact hG₁_anti.antitoneOn ⟨hx.1, hx.2.le⟩ ⟨hc_pos.le, le_rfl⟩ hx.2.le
  have hlimR : limRight g c = R (shift 1 kPos) := by
    rw [limRight_def]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨g 1, mem_image_of_mem g ⟨hc_lt_one, le_rfl⟩⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [hg_right hx, ← hG₂_c]
      exact hG₂_anti.antitoneOn ⟨le_rfl, hc_lt_one.le⟩ ⟨hx.1.le, hx.2⟩ hx.1.le
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hdist⟩ :=
        Metric.continuousWithinAt_iff.mp (hG₂_cont c ⟨le_rfl, hc_lt_one.le⟩) ε hε
      let x := min 1 (c + δ / 2)
      have hx : x ∈ Ioc c 1 := ⟨lt_min hc_lt_one (by linarith), min_le_left _ _⟩
      have hx_dist : dist x c < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
        linarith [min_le_right 1 (c + δ / 2)]
      have hgx : R (shift 1 kPos) - ε < g x := by
        have hb := hdist ⟨hx.1.le, hx.2⟩ hx_dist
        rw [← hg_right hx, hG₂_c, Real.dist_eq, abs_sub_lt_iff] at hb
        linarith [hb.2]
      have hle := le_csSup ⟨1, by
        rintro _ ⟨y, hy, rfl⟩
        rw [hg_right hy]
        exact (hG₂_anti.antitoneOn ⟨le_rfl, hc_lt_one.le⟩ ⟨hy.1.le, hy.2⟩ hy.1.le).trans
          (hG₂_c.symm ▸ dlmR_le_one hAdm _)⟩ (mem_image_of_mem g hx)
      linarith
  have hg_dlm : IsDecreasingLorenzMap g c := by
    refine ⟨⟨hc_pos, hc_lt_one⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases lt_trichotomy x c with hlt | rfl | hgt
      · rw [hg_left ⟨hx.1, hlt⟩]
        exact ⟨(dlmL_nonneg hAdm _).trans
            (hG₁_c ▸ hG₁_anti.antitoneOn ⟨hx.1, hlt.le⟩ ⟨hc_pos.le, le_rfl⟩ hlt.le),
          hG₁_zero ▸ hG₁_anti.antitoneOn ⟨le_rfl, hc_pos.le⟩ ⟨hx.1, hlt.le⟩ hx.1⟩
      · dsimp [g]
        rw [ite_eq_right (not_lt_of_ge hc_pos.le), ite_eq_right (lt_irrefl c), ite_eq_left rfl]
        exact ⟨hc_pos.le, hc_lt_one.le⟩
      · rw [hg_right ⟨hgt, hx.2⟩]
        exact ⟨hG₂_one ▸ hG₂_anti.antitoneOn ⟨hgt.le, hx.2⟩ ⟨hc_lt_one.le, le_rfl⟩ hx.2,
          (hG₂_anti.antitoneOn ⟨le_rfl, hc_lt_one.le⟩ ⟨hgt.le, hx.2⟩ hgt.le).trans
            (hG₂_c.symm ▸ dlmR_le_one hAdm _)⟩
    · exact (hG₁_cont.mono Ico_subset_Icc_self).congr hg_left
    · exact (hG₁_anti.mono Ico_subset_Icc_self).congr hg_left.symm
    · exact (hG₂_cont.mono Ioc_subset_Icc_self).congr hg_right
    · exact (hG₂_anti.mono Ioc_subset_Icc_self).congr hg_right.symm
    · rw [hg_left ⟨le_rfl, hc_pos⟩, hG₁_zero]
    · rw [hg_right ⟨hc_lt_one, le_rfl⟩, hG₂_one]
    · rw [hlimL, hlimR]
      have hkPos1_D : shift 1 kPos ∈ dlmDenseSet kNeg kPos :=
        (mem_dlmDenseSet_iff_shift_one hAdm.2).mp hkPos_D
      exact (dlmL_le_dlmR hAdm _).trans_lt
        (((dlmR_le_dlmL_of_altLt hAdm hJump).1).trans_lt ((dlmR_sub_dlmL hAdm).1 hkPos1_D))
  have hitin_step : ∀ {ω : ℕ → Sym}, ω ∈ dlmDenseSet kNeg kPos →
      ∀ {x : ℝ}, x ∈ Ioo (L ω) (R ω) →
        itinerary g c x 0 = ω 0 ∧ g x ∈ Ioo (L (shift 1 ω)) (R (shift 1 ω)) := by
    intro ω hωD x hx
    have hωΩ := hωD.1
    rcases Sym.eq_one_or_eq_two (ω 0) with h0 | h0
    · have hxc : x < c := hx.2.trans_le (hR_le_c_of_one hωΩ h0)
      have hx0 : 0 ≤ x := (dlmL_nonneg hAdm ω).trans hx.1.le
      refine ⟨(itinerary_zero_eq_one_iff.mpr hxc).trans h0.symm, ?_⟩
      rw [hg_left ⟨hx0, hxc⟩, hG₁_eval hωΩ h0 ⟨hx.1.le, hx.2.le⟩]
      exact dlmPiece_mem_Ioo hAdm hωΩ hx
    · have hcx : c < x := (hc_le_L_of_two hωΩ h0).trans_lt hx.1
      have hx1 : x ≤ 1 := hx.2.le.trans (dlmR_le_one hAdm ω)
      refine ⟨(itinerary_zero_eq_two_iff.mpr hcx.le).trans h0.symm, ?_⟩
      rw [hg_right ⟨hcx, hx1⟩, hG₂_eval hωΩ h0 ⟨hx.1.le, hx.2.le⟩]
      exact dlmPiece_mem_Ioo hAdm hωΩ hx
  have hitin_eq : ∀ n : ℕ, ∀ {ω : ℕ → Sym}, ω ∈ dlmDenseSet kNeg kPos →
      ∀ {x : ℝ}, x ∈ Ioo (L ω) (R ω) → itinerary g c x n = ω n := by
    intro n
    induction n with
    | zero => intro ω hωD x hx; exact (hitin_step hωD hx).1
    | succ n ih =>
      intro ω hωD x hx
      obtain ⟨_, hgx⟩ := hitin_step hωD hx
      have hω1D : shift 1 ω ∈ dlmDenseSet kNeg kPos :=
        (mem_dlmDenseSet_iff_shift_one hωD.1).mp hωD
      have his := ih hω1D hgx
      rw [← shift_one_itinerary, shift_apply, shift_apply, add_comm 1 n] at his
      exact his
  have hkNeg_eq : kneadingNeg g c = kNeg := by
    have htend := hg_dlm.tendsto_itinerary_nhdsLT ⟨hc_pos, hc_lt_one.le⟩
    have hev : ∀ᶠ y in 𝓝[<] c, itinerary g c y = kNeg := by
      filter_upwards [Ioo_mem_nhdsLT hLkNeg_lt_c] with y hy
      exact funext fun n ↦ hitin_eq n hkNeg_D hy
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  have hkPos_eq : kneadingPos g c = kPos := by
    have htend := hg_dlm.tendsto_itinerary_nhdsGT ⟨hc_pos.le, hc_lt_one⟩
    have hev : ∀ᶠ y in 𝓝[>] c, itinerary g c y = kPos := by
      filter_upwards [Ioo_mem_nhdsGT hc_lt_RkPos] with y hy
      exact funext fun n ↦ hitin_eq n hkPos_D (hc_eq_LkPos ▸ hy)
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  exact ⟨g, c, hg_dlm, hkNeg_eq, hkPos_eq,
    by rw [hg_dlm.kneadingSpace_eq_omegaSpace, hkNeg_eq, hkPos_eq]⟩

end Papers.arxiv_2610_03327

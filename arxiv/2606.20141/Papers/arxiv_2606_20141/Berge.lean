module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pinzhang (Jack) Cheng, "DASH: A Dimensionality
   Reduction Method for Large-scale Convex MIQP with Applications in Subset Portfolio
   Selection", arXiv:2606.20141, https://arxiv.org/abs/2606.20141. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Bases
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith

/-!
# Berge's Minimum Theorem and Sequential Hemicontinuity

This module formalizes the topological correspondence results from `arXiv:2606.20141`:
- **Proposition 1 (labeled `prop2` in `main.tex`, Appendix A.2)**: Sequential characterization of
  upper hemicontinuity for compact-valued correspondences.
- **Proposition 2 (labeled `prop3` in `main.tex`, Appendix A.2)**: Sequential forward and converse
  characterizations of lower hemicontinuity.
- **Theorem 1 (`theo1`)**: Berge's Minimum Theorem (continuity of the value function `f*`,
  upper hemicontinuity of the argmin correspondence `X*`, convexity under convex `f` and `X`,
  and single-valued continuity of `x*` under strict convexity), together with a pointwise form
  used in proving Theorem 2.

## Main definitions

- `Papers.arxiv_2606_20141.correspondenceMin`: Minimum value function
  `f*(t) = inf {f(t, x) : x ∈ X(t)}`.
- `Papers.arxiv_2606_20141.correspondenceArgmin`: Argmin correspondence
  `X*(t) = {x ∈ X(t) : f(t, x) = f*(t)}`.

## Main results

- `Papers.arxiv_2606_20141.proposition2_uhc_iff_seq_subseq`
- `Papers.arxiv_2606_20141.proposition3_lhc_forward`
- `Papers.arxiv_2606_20141.proposition3_lhc_converse`
- `Papers.arxiv_2606_20141.berge_minimum_at`
- `Papers.arxiv_2606_20141.theorem1_berge_minimum`
- `Papers.arxiv_2606_20141.theorem1_berge_minimum_convex`
- `Papers.arxiv_2606_20141.theorem1_berge_minimum_strictConvex`
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2606_20141

/-- Value function `f*(t) = inf {f(t, x) : x ∈ X(t)}` associated to a correspondence `X`. -/
noncomputable def correspondenceMin {α β : Type*} (f : α → β → ℝ) (X : α → Set β) (t : α) : ℝ :=
  sInf (f t '' X t)

/-- Argmin correspondence `X*(t) = {x ∈ X(t) : f(t, x) = f*(t)}`. -/
noncomputable def correspondenceArgmin {α β : Type*} (f : α → β → ℝ) (X : α → Set β) (t : α) :
    Set β :=
  {x ∈ X t | f t x = correspondenceMin f X t}

/-- Infimum characterization of `correspondenceMin`. -/
theorem correspondenceMin_eq_sInf {α β : Type*} (f : α → β → ℝ) (X : α → Set β) (t : α) :
    correspondenceMin f X t = sInf (f t '' X t) := by
  rfl

/-- Membership characterization for `correspondenceArgmin`. -/
theorem mem_correspondenceArgmin_iff {α β : Type*} {f : α → β → ℝ} {X : α → Set β} {t : α}
    {x : β} :
    x ∈ correspondenceArgmin f X t ↔ x ∈ X t ∧ f t x = correspondenceMin f X t := by
  exact Iff.rfl

/-- Attainment of the minimum on a nonempty compact set. -/
theorem exists_mem_correspondenceArgmin {α β : Type*} [TopologicalSpace β]
    {f : α → β → ℝ} {X : α → Set β} {t : α}
    (hK : IsCompact (X t)) (hne : (X t).Nonempty) (hf : ContinuousOn (f t) (X t)) :
    (correspondenceArgmin f X t).Nonempty := by
  obtain ⟨x, hxX, hmin⟩ := hK.exists_isMinOn hne hf
  refine ⟨x, hxX, le_antisymm ?_ ?_⟩
  · exact le_csInf (hne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hmin hy)
  · exact csInf_le ⟨f t x, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩ ⟨x, hxX, rfl⟩

/-- Every element of `X t` has objective value at least `correspondenceMin f X t` when `f t` is
continuous on compact `X t`. -/
theorem correspondenceMin_le {α β : Type*} [TopologicalSpace β]
    {f : α → β → ℝ} {X : α → Set β} {t : α}
    (hK : IsCompact (X t)) (hf : ContinuousOn (f t) (X t)) {x : β} (hx : x ∈ X t) :
    correspondenceMin f X t ≤ f t x := by
  obtain ⟨x₀, _, hmin⟩ := hK.exists_isMinOn ⟨x, hx⟩ hf
  exact csInf_le ⟨f t x₀, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩ ⟨x, hx, rfl⟩

/-- **Proposition 1 (labeled `prop2` in `main.tex`, Appendix A.2)**: Sequential characterization of
upper hemicontinuity for a compact-valued correspondence `X : α → Set β` at `t`. -/
theorem proposition2_uhc_iff_seq_subseq {α β : Type*}
    [TopologicalSpace α] [FirstCountableTopology α] [PseudoMetricSpace β]
    {X : α → Set β} {t : α} (hK : IsCompact (X t)) :
    UpperHemicontinuousAt X t ↔
      ∀ (seq : ℕ → α) (xseq : ℕ → β),
        Tendsto seq atTop (𝓝 t) →
        (∀ n, xseq n ∈ X (seq n)) →
        ∃ (φ : ℕ → ℕ) (x : β),
          StrictMono φ ∧ x ∈ X t ∧ Tendsto (xseq ∘ φ) atTop (𝓝 x) := by
  constructor
  · intro hUHC seq xseq hseq hxseq
    have hU : ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∃ z ∈ X t, dist (xseq n) z < 1 / ((m : ℝ) + 1) := by
      intro m
      let U : Set β := ⋃ z ∈ X t, Metric.ball z (1 / ((m : ℝ) + 1))
      have hUopen : IsOpen U := isOpen_biUnion fun z _ ↦ Metric.isOpen_ball
      have hXU : X t ⊆ U := fun z hz ↦ Set.mem_biUnion hz (Metric.mem_ball_self (by positivity))
      have hev : ∀ᶠ n in atTop, X (seq n) ⊆ U :=
        hseq.eventually (hUHC.forall_isOpen U hUopen hXU)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
      refine ⟨N, fun n hn ↦ ?_⟩
      obtain ⟨z, hzX, hdist⟩ := Set.mem_iUnion₂.mp (hN n hn (hxseq n))
      exact ⟨z, hzX, hdist⟩
    choose N hN using hU
    let φ : ℕ → ℕ := Nat.rec (N 0) fun m prev ↦ max (prev + 1) (N (m + 1))
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦ by
      change φ m < max (φ m + 1) (N (m + 1))
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    have hφ_ge : ∀ m, N m ≤ φ m := fun m ↦ by
      cases m with
      | zero => exact le_rfl
      | succ m => exact Nat.le_max_right _ _
    have hex_z : ∀ m, ∃ z ∈ X t, dist (xseq (φ m)) z < 1 / ((m : ℝ) + 1) :=
      fun m ↦ hN m (φ m) (hφ_ge m)
    choose z hzX hzdist using hex_z
    obtain ⟨x, hxX, ψ, hψ_mono, hzlim⟩ := hK.isSeqCompact hzX
    refine ⟨φ ∘ ψ, x, hφ_mono.comp hψ_mono, hxX, ?_⟩
    rw [Metric.tendsto_atTop] at hzlim ⊢
    intro ε hε
    obtain ⟨K₁, hK₁⟩ := hzlim (ε / 2) (half_pos hε)
    obtain ⟨K₂, hK₂⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
    have h1 : dist (z (ψ k)) x < ε / 2 := hK₁ k (le_of_max_le_left hk)
    have hψk : K₂ ≤ ψ k := le_trans (le_of_max_le_right hk) (hψ_mono.id_le k)
    have h2 : dist (xseq (φ (ψ k))) (z (ψ k)) < ε / 2 := by
      calc dist (xseq (φ (ψ k))) (z (ψ k))
          < 1 / ((ψ k : ℝ) + 1) := hzdist (ψ k)
        _ ≤ 1 / ((K₂ : ℝ) + 1) := by
            gcongr
        _ < ε / 2 := hK₂
    calc dist ((xseq ∘ (φ ∘ ψ)) k) x
        ≤ dist (xseq (φ (ψ k))) (z (ψ k)) + dist (z (ψ k)) x := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h2 h1
      _ = ε := add_halves ε
  · intro hseq_crit
    rw [upperHemicontinuousAt_iff_forall_isOpen]
    intro U hU hXU
    by_contra hnot
    have hfreq : ∃ᶠ t' in 𝓝 t, ¬(X t' ⊆ U) := Filter.not_eventually.mp hnot
    obtain ⟨seq, hseq, hnotSub⟩ := exists_seq_forall_of_frequently hfreq
    have hex : ∀ n, ∃ y, y ∈ X (seq n) ∧ y ∉ U := fun n ↦ Set.not_subset.mp (hnotSub n)
    choose xseq hxmem hxnotU using hex
    obtain ⟨φ, x, _, hxX, hxlim⟩ := hseq_crit seq xseq hseq hxmem
    obtain ⟨k, hk⟩ := (hxlim.eventually (hU.mem_nhds (hXU hxX))).exists
    exact hxnotU (φ k) hk

/-- **Proposition 2 (labeled `prop3` in `main.tex`, forward direction, Appendix A.2)**: If `X` is
lower hemicontinuous at `t` with nonempty values and `x ∈ X t`, then every sequence `seq → t`
admits a sequence `xseq n ∈ X (seq n)` converging to `x`. -/
theorem proposition3_lhc_forward {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β]
    {X : α → Set β} {t : α} {x : β}
    [(𝓝 x).IsCountablyGenerated]
    (hLHC : LowerHemicontinuousAt X t) (hne : ∀ t', (X t').Nonempty) (hx : x ∈ X t)
    {seq : ℕ → α} (hseq : Tendsto seq atTop (𝓝 t)) :
    ∃ xseq : ℕ → β, (∀ n, xseq n ∈ X (seq n)) ∧ Tendsto xseq atTop (𝓝 x) := by
  classical
  obtain ⟨y, hy_ev, hy_lim⟩ := hLHC.exists_seq_tendsto hseq hx
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hy_ev
  refine ⟨fun n ↦ if n ≥ N then y n else (hne (seq n)).some, fun n ↦ ?_, ?_⟩
  · by_cases hn : n ≥ N
    · simp only [hn, ↓reduceIte]
      exact hN n hn
    · simp only [hn, ↓reduceIte]
      exact (hne (seq n)).some_mem
  · refine hy_lim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    simp [hn]

/-- **Proposition 2 (labeled `prop3` in `main.tex`, converse direction, Appendix A.2)**:
Subsequential criterion for lower hemicontinuity at `t`. -/
theorem proposition3_lhc_converse {α β : Type*}
    [TopologicalSpace α] [FirstCountableTopology α] [TopologicalSpace β]
    {X : α → Set β} {t : α}
    (hcrit : ∀ x ∈ X t, ∀ seq : ℕ → α, Tendsto seq atTop (𝓝 t) →
      ∃ (φ : ℕ → ℕ) (xseq : ℕ → β),
        StrictMono φ ∧ (∀ k, xseq k ∈ X (seq (φ k))) ∧ Tendsto xseq atTop (𝓝 x)) :
    LowerHemicontinuousAt X t := by
  rw [lowerHemicontinuousAt_iff]
  intro U hU ⟨x, hxX, hxU⟩
  by_contra hnot
  have hfreq : ∃ᶠ t' in 𝓝 t, ¬(X t' ∩ U).Nonempty := Filter.not_eventually.mp hnot
  obtain ⟨seq, hseq, hdisj⟩ := exists_seq_forall_of_frequently hfreq
  obtain ⟨φ, xseq, _, hxmem, hxlim⟩ := hcrit x hxX seq hseq
  obtain ⟨k, hk⟩ := (hxlim.eventually (hU.mem_nhds hxU)).exists
  exact hdisj (φ k) ⟨xseq k, hxmem k, hk⟩

/-- Pointwise **Berge's Minimum Theorem**: Continuity of `f*` and upper hemicontinuity of `X*`
at a point `t₀`. -/
theorem berge_minimum_at {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β → ℝ} {X : α → Set β} {t₀ : α}
    (hf : ∀ x ∈ X t₀, ContinuousAt (Function.uncurry f) (t₀, x))
    (hf_near : ∀ᶠ t in 𝓝 t₀, ContinuousOn (f t) (X t))
    (hK₀ : IsCompact (X t₀)) (hne₀ : (X t₀).Nonempty)
    (hK_near : ∀ᶠ t in 𝓝 t₀, IsCompact (X t) ∧ (X t).Nonempty)
    (hUHC : UpperHemicontinuousAt X t₀) (hLHC : LowerHemicontinuousAt X t₀) :
    ContinuousAt (correspondenceMin f X) t₀ ∧
      UpperHemicontinuousAt (correspondenceArgmin f X) t₀ := by
  have hf₀ : ContinuousOn (f t₀) (X t₀) := fun x hx ↦
    ((hf x hx).comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hcont : ContinuousAt (correspondenceMin f X) t₀ := by
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    -- Upper bound: f*(t) < f*(t₀) + ε via lower hemicontinuity
    obtain ⟨x₀, hx₀X, hx₀eq⟩ := exists_mem_correspondenceArgmin hK₀ hne₀ hf₀
    have hupper : ∀ᶠ t in 𝓝 t₀, correspondenceMin f X t < correspondenceMin f X t₀ + ε := by
      have hopen_prod :
          {p : α × β | f p.1 p.2 < correspondenceMin f X t₀ + ε} ∈ 𝓝 (t₀, x₀) := by
        have hlt : Function.uncurry f (t₀, x₀) < correspondenceMin f X t₀ + ε := by
          simp only [Function.uncurry, hx₀eq]
          linarith
        exact (hf x₀ hx₀X).preimage_mem_nhds (Iio_mem_nhds hlt)
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hopen_prod
      obtain ⟨U, hU, V, hV, hUV⟩ := hopen_prod
      obtain ⟨V', hV'sub, hV'open, hx₀V'⟩ := mem_nhds_iff.mp hV
      have hlhc := (lowerHemicontinuousAt_iff.mp hLHC) V' hV'open ⟨x₀, hx₀X, hx₀V'⟩
      filter_upwards [hU, hlhc, hK_near, hf_near] with t htU ⟨y, hyX, hyV'⟩ ⟨hKt, _⟩ hft
      have hlt : f t y < correspondenceMin f X t₀ + ε := hUV (Set.mk_mem_prod htU (hV'sub hyV'))
      exact lt_of_le_of_lt (correspondenceMin_le hKt hft hyX) hlt
    -- Lower bound: f*(t₀) - ε < f*(t) via upper hemicontinuity and compactness of X t₀
    have hlower : ∀ᶠ t in 𝓝 t₀, correspondenceMin f X t₀ - ε < correspondenceMin f X t := by
      have hcover : ∀ x ∈ X t₀, ∃ (U : Set α) (V : Set β),
          IsOpen U ∧ t₀ ∈ U ∧ IsOpen V ∧ x ∈ V ∧
          ∀ t ∈ U, ∀ y ∈ V, correspondenceMin f X t₀ - ε < f t y := by
        intro x hx
        have hgt : correspondenceMin f X t₀ - ε < Function.uncurry f (t₀, x) := by
          have hle := correspondenceMin_le hK₀ hf₀ hx
          simp only [Function.uncurry]
          linarith
        have hmem := (hf x hx).preimage_mem_nhds (Ioi_mem_nhds hgt)
        rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
        obtain ⟨U, hU, V, hV, hUV⟩ := hmem
        obtain ⟨U', hU'sub, hU'open, ht₀U'⟩ := mem_nhds_iff.mp hU
        obtain ⟨V', hV'sub, hV'open, hxV'⟩ := mem_nhds_iff.mp hV
        exact ⟨U', V', hU'open, ht₀U', hV'open, hxV',
          fun t ht y hy ↦ hUV (Set.mk_mem_prod (hU'sub ht) (hV'sub hy))⟩
      choose U V hUopen ht₀U hVopen hxV hUV using hcover
      obtain ⟨s, hs⟩ := hK₀.elim_finite_subcover (fun x : X t₀ ↦ V x.1 x.2)
        (fun x ↦ hVopen x.1 x.2)
        (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxV y hy⟩)
      let W : Set β := ⋃ x ∈ s, V x.1 x.2
      have hWopen : IsOpen W := isOpen_biUnion fun x _ ↦ hVopen x.1 x.2
      have hXW : X t₀ ⊆ W := hs
      have hUinter : (⋂ x ∈ s, U x.1 x.2) ∈ 𝓝 t₀ :=
        (isOpen_biInter_finset fun x _ ↦ hUopen x.1 x.2).mem_nhds
          (Set.mem_iInter₂.mpr fun x _ ↦ ht₀U x.1 x.2)
      filter_upwards [hUinter, hUHC.forall_isOpen W hWopen hXW, hK_near, hf_near] with
          t htU hXtW ⟨hKt, hnet⟩ hft
      obtain ⟨y, hyX, hyeq⟩ := exists_mem_correspondenceArgmin hKt hnet hft
      obtain ⟨x, hxs, hyV⟩ := Set.mem_iUnion₂.mp (hXtW hyX)
      rw [← hyeq]
      exact hUV x.1 x.2 t (Set.mem_iInter₂.mp htU x hxs) y hyV
    filter_upwards [hupper, hlower] with t h1 h2
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  refine ⟨hcont, ?_⟩
  -- Upper hemicontinuity of X* at t₀
  rw [upperHemicontinuousAt_iff_forall_isOpen]
  intro W hWopen hXstarW
  let K : Set β := X t₀ \ W
  have hKcomp : IsCompact K := hK₀.diff hWopen
  by_cases hKempty : K = ∅
  · have hXW : X t₀ ⊆ W := Set.sdiff_eq_empty.mp hKempty
    filter_upwards [hUHC.forall_isOpen W hWopen hXW] with t hXtW x hx
    exact hXtW hx.1
  · have hKne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hKempty
    have hKsub : K ⊆ X t₀ := Set.sdiff_subset
    obtain ⟨z₀, hz₀K, hz₀min⟩ := hKcomp.exists_isMinOn hKne (hf₀.mono hKsub)
    have hgap : correspondenceMin f X t₀ < f t₀ z₀ := by
      have hle := correspondenceMin_le hK₀ hf₀ (hKsub hz₀K)
      refine lt_of_le_of_ne hle fun heq ↦ hz₀K.2 (hXstarW ⟨hKsub hz₀K, heq.symm⟩)
    set δ := (f t₀ z₀ - correspondenceMin f X t₀) / 3 with hδ_def
    have hδpos : 0 < δ := by linarith
    have hcover : ∀ x ∈ K, ∃ (U : Set α) (V : Set β),
        IsOpen U ∧ t₀ ∈ U ∧ IsOpen V ∧ x ∈ V ∧
        ∀ t ∈ U, ∀ y ∈ V, correspondenceMin f X t₀ + 2 * δ < f t y := by
      intro x hxK
      have hgt : correspondenceMin f X t₀ + 2 * δ < Function.uncurry f (t₀, x) := by
        have hzx : f t₀ z₀ ≤ f t₀ x := hz₀min hxK
        simp only [Function.uncurry]
        linarith
      have hmem := (hf x (hKsub hxK)).preimage_mem_nhds (Ioi_mem_nhds hgt)
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
      obtain ⟨U, hU, V, hV, hUV⟩ := hmem
      obtain ⟨U', hU'sub, hU'open, ht₀U'⟩ := mem_nhds_iff.mp hU
      obtain ⟨V', hV'sub, hV'open, hxV'⟩ := mem_nhds_iff.mp hV
      exact ⟨U', V', hU'open, ht₀U', hV'open, hxV',
        fun t ht y hy ↦ hUV (Set.mk_mem_prod (hU'sub ht) (hV'sub hy))⟩
    choose U V hUopen ht₀U hVopen hxV hUV using hcover
    obtain ⟨s, hs⟩ := hKcomp.elim_finite_subcover (fun x : K ↦ V x.1 x.2)
      (fun x ↦ hVopen x.1 x.2)
      (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxV y hy⟩)
    let Vtot : Set β := ⋃ x ∈ s, V x.1 x.2
    have hVtotOpen : IsOpen Vtot := isOpen_biUnion fun x _ ↦ hVopen x.1 x.2
    have hXsub : X t₀ ⊆ W ∪ Vtot := fun y hy ↦ by
      by_cases hyW : y ∈ W
      · exact Or.inl hyW
      · exact Or.inr (hs ⟨hy, hyW⟩)
    have hUinter : (⋂ x ∈ s, U x.1 x.2) ∈ 𝓝 t₀ :=
      (isOpen_biInter_finset fun x _ ↦ hUopen x.1 x.2).mem_nhds
        (Set.mem_iInter₂.mpr fun x _ ↦ ht₀U x.1 x.2)
    have hcont_lt : ∀ᶠ t in 𝓝 t₀, correspondenceMin f X t < correspondenceMin f X t₀ + δ :=
      hcont.eventually (Iio_mem_nhds (by linarith))
    filter_upwards [hUinter, hUHC.forall_isOpen (W ∪ Vtot) (hWopen.union hVtotOpen) hXsub,
      hcont_lt] with t htU hXtWV hflt y ⟨hyX, hyeq⟩
    rcases hXtWV hyX with hyW | hyVtot
    · exact hyW
    · obtain ⟨x, hxs, hyV⟩ := Set.mem_iUnion₂.mp hyVtot
      have hgt := hUV x.1 x.2 t (Set.mem_iInter₂.mp htU x hxs) y hyV
      linarith

/-- **Theorem 1 (`theo1`, Part 1 — Berge's Minimum Theorem)**: If `f` is continuous on `α × β`
and `X : α → Set β` is a nonempty compact-valued continuous (upper and lower hemicontinuous)
correspondence, then `f*` is continuous on `α` and `X*` is upper hemicontinuous on `α`. -/
theorem theorem1_berge_minimum {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β → ℝ} {X : α → Set β}
    (hf : Continuous (Function.uncurry f))
    (hK : ∀ t, IsCompact (X t)) (hne : ∀ t, (X t).Nonempty)
    (hUHC : UpperHemicontinuous X) (hLHC : LowerHemicontinuous X) :
    Continuous (correspondenceMin f X) ∧ UpperHemicontinuous (correspondenceArgmin f X) := by
  have hpt : ∀ t, ContinuousAt (correspondenceMin f X) t ∧
      UpperHemicontinuousAt (correspondenceArgmin f X) t := fun t ↦
    berge_minimum_at
      (fun x _ ↦ hf.continuousAt)
      (Filter.Eventually.of_forall fun s ↦
        (hf.comp (continuous_const.prodMk continuous_id)).continuousOn)
      (hK t) (hne t)
      (Filter.Eventually.of_forall fun s ↦ ⟨hK s, hne s⟩)
      (hUHC.upperHemicontinuousAt t)
      (hLHC.lowerHemicontinuousAt t)
  exact ⟨continuous_iff_continuousAt.mpr fun t ↦ (hpt t).1,
    upperHemicontinuous_iff.mpr fun t ↦ (hpt t).2⟩

/-- **Theorem 1 (`theo1`, Part 2 — Convexity of argmin)**: If `X(t)` is convex and `f(t, ·)` is
convex on `X(t)`, then `X*(t)` is convex. -/
theorem theorem1_berge_minimum_convex {α β : Type*} [TopologicalSpace β]
    [AddCommMonoid β] [Module ℝ β]
    {f : α → β → ℝ} {X : α → Set β} {t : α}
    (hK : IsCompact (X t)) (hf_cont : ContinuousOn (f t) (X t))
    (hXconv : Convex ℝ (X t)) (hf_conv : ConvexOn ℝ (X t) (f t)) :
    Convex ℝ (correspondenceArgmin f X t) := by
  intro x hx y hy a b ha hb hab
  have hxyX : a • x + b • y ∈ X t := hXconv hx.1 hy.1 ha hb hab
  refine ⟨hxyX, le_antisymm ?_ (correspondenceMin_le hK hf_cont hxyX)⟩
  calc f t (a • x + b • y)
      ≤ a * f t x + b * f t y := hf_conv.2 hx.1 hy.1 ha hb hab
    _ = a * correspondenceMin f X t + b * correspondenceMin f X t := by rw [hx.2, hy.2]
    _ = (a + b) * correspondenceMin f X t := by rw [add_mul]
    _ = correspondenceMin f X t := by rw [hab, one_mul]

/-- **Theorem 1 (`theo1`, Part 3 — Strict convexity yields continuous single-valued argmin)**:
If `f` is continuous, `X` is nonempty compact convex-valued and continuous, and `f(t, ·)` is
strictly convex on `X(t)` for each `t`, then `X*` is single-valued and the unique minimizer
function `x* : α → β` is continuous. -/
theorem theorem1_berge_minimum_strictConvex {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [Module ℝ β]
    {f : α → β → ℝ} {X : α → Set β}
    (hf : Continuous (Function.uncurry f))
    (hK : ∀ t, IsCompact (X t)) (hne : ∀ t, (X t).Nonempty)
    (hUHC : UpperHemicontinuous X) (hLHC : LowerHemicontinuous X)
    (hXconv : ∀ t, Convex ℝ (X t)) (hf_sconv : ∀ t, StrictConvexOn ℝ (X t) (f t)) :
    ∃ xstar : α → β, (∀ t, correspondenceArgmin f X t = {xstar t}) ∧ Continuous xstar := by
  have hberge := theorem1_berge_minimum hf hK hne hUHC hLHC
  have hex : ∀ t, ∃ x, correspondenceArgmin f X t = {x} := fun t ↦ by
    have hft : ContinuousOn (f t) (X t) :=
      (hf.comp (continuous_const.prodMk continuous_id)).continuousOn
    obtain ⟨x, hx⟩ := exists_mem_correspondenceArgmin (hK t) (hne t) hft
    refine ⟨x, Set.ext fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ hx⟩⟩
    by_contra hne_yx
    have hmidX : ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • x) ∈ X t :=
      hXconv t hy.1 hx.1 (by norm_num) (by norm_num) (by norm_num)
    have hlt : f t ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • x) <
        (1 / 2 : ℝ) * f t y + (1 / 2 : ℝ) * f t x :=
      (hf_sconv t).2 hy.1 hx.1 hne_yx (by norm_num) (by norm_num) (by norm_num)
    have hmin := correspondenceMin_le (hK t) hft hmidX
    rw [hy.2, hx.2] at hlt
    linarith
  choose xstar hxstar using hex
  refine ⟨xstar, hxstar, ?_⟩
  rw [← upperHemicontinuous_singleton_iff]
  have heq : (fun t ↦ ({xstar t} : Set β)) = correspondenceArgmin f X :=
    funext fun t ↦ (hxstar t).symm
  rw [heq]
  exact hberge.2

end Papers.arxiv_2606_20141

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

public import Papers.arxiv_2610_03327.BifurcationNull
public import Papers.arxiv_2610_03327.KneadingDeterminant
public import Papers.arxiv_2610_03327.LinearFamily
public import Papers.arxiv_2610_03327.Plateaux
public import Papers.arxiv_2610_03327.SymbolicDimension
public import Papers.arxiv_2610_03327.SymbolicRightContinuity

import Mathlib.Data.Set.Countable

/-!
# Continuity of Survivor Topological Entropy in Expansive Decreasing Lorenz Maps

This module formalizes, in Lean under standard Lean axioms, Proposition `\label{continuity}`
([Raith 1994, Cor. 1.1]) for topologically expansive decreasing Lorenz maps:

1. **Right-endpoint antitonicity and nonpositive left endpoint ($a \le 0$)**: for any
   $f \in \mathrm{EDLM}$ with critical point $c$, `survivorEntropy f c a b = 0` whenever
   $a \le 0$ and $b \in [c, 1)$, and $b \mapsto h_{\mathrm{top}}(S_f(a, b))$ is antitone on
   $[c, 1)$ for all $a \le c$.
2. **Left-continuity on $(c, 1)$**: at $b \in (c, 1)$ and $a \in (0, c]$,
   $\tau_f(b'+) \to \tau_f(b-)$ as $b' \uparrow b$, and
   $h_{\mathrm{top}}(\Omega(\tau_f(a-), \tau_f(b-))) =
   h_{\mathrm{top}}(\Omega(\tau_f(a-), \tau_f(b+)))$, combining with antitonicity and upper
   semicontinuity to yield left-continuity.
3. **Right-continuity on $[c, 1)$**: transferring symbolic right-continuity
   (`continuousWithinAt_symEntropy_omegaSpace_right_altLt`) via `upperItinerary` gives
   right-continuity of $b \mapsto h_{\mathrm{top}}(S_f(a, b))$ on $[c, 1)$.
4. **Main continuity theorem and reflected left-endpoint continuity**: for
   fixed $a \le c$, `ContinuousOn (survivorEntropy f c a) (Ico c 1)`; by reflection symmetry
   ($\widehat{f} = R \circ f \circ R$), for fixed $b \in [c, 1)$,
   $a \mapsto h_{\mathrm{top}}(S_f(a, b))$ is monotone and continuous on $(0, c]$, together with
   specializations to `negDoublingMap` and `survivorDim`.

## Main declarations

* `Papers.arxiv_2610_03327.IsExpansiveDecreasingLorenzMap.survivorEntropy_eq_zero_of_nonpos`:
  vanishing of survivor entropy when $a \le 0$ and $b \in [c, 1)$.
* `Papers.arxiv_2610_03327.IsExpansiveDecreasingLorenzMap.survivorEntropy_anti_right`:
  antitonicity of $b \mapsto h_{\mathrm{top}}(S_f(a, b))$ on $[c, 1)$ for $a \le c$.
* `IsExpansiveDecreasingLorenzMap.continuousWithinAt_survivorEntropy_nhdsLT`,
  `IsExpansiveDecreasingLorenzMap.continuousWithinAt_survivorEntropy_nhdsGT`:
  left- and right-continuity of $b \mapsto h_{\mathrm{top}}(S_f(a, b))$ on $[c, 1)$.
* `Papers.arxiv_2610_03327.IsExpansiveDecreasingLorenzMap.continuousOn_survivorEntropy_right`:
  continuity of $b \mapsto h_{\mathrm{top}}(S_f(a, b))$ on $[c, 1)$ for $a \le c$.
* `Papers.arxiv_2610_03327.IsExpansiveDecreasingLorenzMap.monotoneOn_survivorEntropy_left`,
  `Papers.arxiv_2610_03327.IsExpansiveDecreasingLorenzMap.continuousOn_survivorEntropy_left`:
  monotonicity and continuity of $a \mapsto h_{\mathrm{top}}(S_f(a, b))$ on $(0, c]$ for
  $b \in [c, 1)$ via reflection.
* `Papers.arxiv_2610_03327.continuousOn_survivorEntropy_negDoublingMap_right`,
  `Papers.arxiv_2610_03327.continuousOn_survivorDim_right`,
  `Papers.arxiv_2610_03327.continuousOn_survivorEntropy_negDoublingMap_left`,
  `Papers.arxiv_2610_03327.continuousOn_survivorDim_left`: continuity of $T_{-2}$ survivor
  entropy and Hausdorff dimension $\eta$ on $[1 / 2, 1)$ and $(0, 1 / 2]$.

## Source correspondence

* `revised.tex` (`arXiv:2610.03327`), Section 2.2 and Section 4.4 / Section 5 continuity appeals
  in the proofs of
  Theorem `\label{theorem2}` and Corollary `\label{coco3}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_03327

open Filter Function Set SymbolicDynamics.FullShift
open scoped Topology symmDiff

/-! ### 1. Nonpositive left endpoints and right-endpoint antitonicity -/

private theorem finite_preimage_iterate_completedMap {f : ℝ → ℝ} {c : ℝ}
    (hf : IsDecreasingLorenzMap f c) (a b : ℝ) (S : Set ℝ) (hS : S.Finite) :
    ∀ n : ℕ, (Icc 0 1 ∩ (completedMap f c a b)^[n] ⁻¹' S).Finite
  | 0 => hS.subset inter_subset_right
  | n + 1 => by
    let T := completedMap f c a b
    let F := Icc 0 1 ∩ T^[n] ⁻¹' S
    have hF : F.Finite := finite_preimage_iterate_completedMap hf a b S hS n
    have hsub : Icc 0 1 ∩ T^[n + 1] ⁻¹' S ⊆
        {c} ∪ ((Ico 0 c ∩ T ⁻¹' F) ∪ (Ioc c 1 ∩ T ⁻¹' F)) := by
      rintro x ⟨hxIcc, hxS⟩
      have hTx : T x ∈ F := by
        refine ⟨hf.mapsTo_completedMap a b hxIcc, ?_⟩
        simpa [T, mem_preimage, Function.iterate_succ_apply] using hxS
      rcases lt_trichotomy x c with hlt | rfl | hgt
      · exact Or.inr (Or.inl ⟨⟨hxIcc.1, hlt⟩, hTx⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨⟨hgt, hxIcc.2⟩, hTx⟩)
    have hinjL : InjOn T (Ico 0 c) := fun x hx y hy hxy ↦ by
      have h1 := completedMap_of_ne f (x := x) (a := a) (b := b) hx.2.ne
      have h2 := completedMap_of_ne f (x := y) (a := a) (b := b) hy.2.ne
      exact (hf.strictAntiOn_left.injOn) hx hy (h1.symm.trans (hxy.trans h2))
    have hinjR : InjOn T (Ioc c 1) := fun x hx y hy hxy ↦ by
      have h1 := completedMap_of_ne f (x := x) (a := a) (b := b) hx.1.ne'
      have h2 := completedMap_of_ne f (x := y) (a := a) (b := b) hy.1.ne'
      exact (hf.strictAntiOn_right.injOn) hx hy (h1.symm.trans (hxy.trans h2))
    have hL : (Ico 0 c ∩ T ⁻¹' F).Finite :=
      (Set.finite_image_iff (hinjL.mono inter_subset_left)).mp
        (hF.subset (by rintro _ ⟨_, hx, rfl⟩; exact hx.2))
    have hR : (Ioc c 1 ∩ T ⁻¹' F).Finite :=
      (Set.finite_image_iff (hinjR.mono inter_subset_left)).mp
        (hF.subset (by rintro _ ⟨_, hx, rfl⟩; exact hx.2))
    exact ((finite_singleton c).union (hL.union hR)).subset hsub

namespace IsExpansiveDecreasingLorenzMap

variable {f : ℝ → ℝ} {c : ℝ}

/-- When $a \le 0$ and $b \in [c, 1)$, the survivor set is countable and
`survivorEntropy f c a b = 0`. -/
theorem survivorEntropy_eq_zero_of_nonpos (hf : IsExpansiveDecreasingLorenzMap f c)
    {a b : ℝ} (ha : a ≤ 0) (hb : b ∈ Ico c 1) :
    survivorEntropy f c a b = 0 := by
  let hD := hf.isDecreasingLorenzMap
  have hac : a ≤ c := ha.trans hD.c_pos.le
  have hab : a < b := ha.trans_lt (hD.c_pos.trans_le hb.1)
  have hsub_ent := hf.survivorEntropy_eq_symEntropy_completedSubshift hac hb.1 hab
  let T := completedMap f c a b
  let E : Set ℝ := ⋃ n : ℕ, Icc 0 1 ∩ T^[n] ⁻¹' ({0, c, 1} : Set ℝ)
  have hE_count : E.Countable :=
    countable_iUnion fun n ↦
      (finite_preimage_iterate_completedMap hD a b {0, c, 1}
        (((finite_singleton (1 : ℝ)).insert c).insert 0) n).countable
  have hcs_sub : completedSubshift f c a b ⊆
      completedItinerary f c a b '' E ∪ {fun _ : ℕ ↦ Sym.two} := by
    rintro _ ⟨x, hxS, rfl⟩
    have hxS' := hxS
    rw [survivorSet_def, ite_eq_left hab] at hxS'
    by_cases hxE : x ∈ E
    · exact Or.inl ⟨x, hxE, rfl⟩
    · right
      rw [mem_singleton_iff]
      ext n
      have hTn_Icc : T^[n] x ∈ Icc 0 1 := (hD.mapsTo_completedMap a b).iterate n hxS'.1
      have hTn_not3 : T^[n] x ∉ ({0, c, 1} : Set ℝ) := fun hmem ↦
        hxE (mem_iUnion.mpr ⟨n, hxS'.1, hmem⟩)
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hTn_not3
      have hTn_pos : 0 < T^[n] x := lt_of_le_of_ne hTn_Icc.1 (Ne.symm hTn_not3.1)
      have hTn_not_Ioo : T^[n] x ∉ Ioo a b := hxS'.2 n
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hTn_not_Ioo
      have hTn_ge_b : b ≤ T^[n] x :=
        hTn_not_Ioo.elim (fun hle ↦ (not_lt_of_ge (hle.trans ha) hTn_pos).elim) id
      have hTn_gt_c : c < T^[n] x := lt_of_le_of_ne (hb.1.trans hTn_ge_b) (Ne.symm hTn_not3.2.1)
      have hac_ne : a ≠ c := (ha.trans_lt hD.c_pos).ne
      rw [completedItinerary_apply, ite_eq_right (fun h ↦ hac_ne h.1),
        ite_eq_right (not_lt_of_gt hTn_gt_c)]
  have hcs_count : (completedSubshift f c a b).Countable :=
    ((hE_count.image _).union (countable_singleton _)).mono hcs_sub
  have hsym0 := symEntropy_eq_of_countable_symmDiff isClosed_empty (mapsTo_empty (shift 1) ∅)
    (hD.isClosed_completedSubshift hac hb.1 hab) (hD.mapsTo_shift_completedSubshift a b)
    (by simpa [symmDiff_def] using hcs_count)
  have hempty : symEntropy (∅ : Set (ℕ → Sym)) = 0 := by
    rw [symEntropy_def, Dynamics.coverEntropy_empty, EReal.toReal_bot]
  rw [hsub_ent, ← hsym0, hempty]

/-- Right-endpoint antitonicity of `survivorEntropy f c a` on $[c, 1)$ whenever $a \le c$. -/
theorem survivorEntropy_anti_right (hf : IsExpansiveDecreasingLorenzMap f c)
    {a b₁ b₂ : ℝ} (ha : a ≤ c) (hb₁ : b₁ ∈ Ico c 1) (hb₂ : b₂ ∈ Ico c 1) (h12 : b₁ ≤ b₂) :
    survivorEntropy f c a b₂ ≤ survivorEntropy f c a b₁ := by
  by_cases ha0 : a ≤ 0
  · rw [hf.survivorEntropy_eq_zero_of_nonpos ha0 hb₁,
      hf.survivorEntropy_eq_zero_of_nonpos ha0 hb₂]
  · have ha_mem : a ∈ Ioc 0 c := ⟨not_le.mp ha0, ha⟩
    rcases h12.eq_or_lt with rfl | hlt
    · exact le_rfl
    · rw [(hf.survivorEntropy_eq_symEntropy_and_negDoubling ha_mem hb₁).1,
        (hf.survivorEntropy_eq_symEntropy_and_negDoubling ha_mem hb₂).1]
      have hb₁Icc : b₁ ∈ Icc 0 1 := ⟨hf.isDecreasingLorenzMap.c_pos.le.trans hb₁.1, hb₁.2.le⟩
      have hb₂Icc : b₂ ∈ Icc 0 1 := ⟨hf.isDecreasingLorenzMap.c_pos.le.trans hb₂.1, hb₂.2.le⟩
      exact symEntropy_omegaSpace_anti_left_mono_right (altLe_refl _)
        (altLe_trans (altLe_of_altLt (hf.altLt_upper_lower_of_lt hb₁Icc hb₂Icc hlt))
          (hf.isDecreasingLorenzMap.altLe_lower_upper hb₂Icc))

/-- Antitonicity predicate form of `survivorEntropy_anti_right` on $[c, 1)$. -/
theorem antitoneOn_survivorEntropy_right (hf : IsExpansiveDecreasingLorenzMap f c)
    {a : ℝ} (ha : a ≤ c) :
    AntitoneOn (survivorEntropy f c a) (Ico c 1) :=
  fun _ hb₁ _ hb₂ h12 ↦ hf.survivorEntropy_anti_right ha hb₁ hb₂ h12

/-! ### 2. Left-continuity on `(c, 1)` -/

/-- For any $b \in (0, 1]$, `upperItinerary f c` converges along `𝓝[<] b` to
`lowerItinerary f c b`. -/
theorem tendsto_upperItinerary_nhdsLT (hf : IsExpansiveDecreasingLorenzMap f c)
    {b : ℝ} (hb : b ∈ Ioc 0 1) :
    Tendsto (upperItinerary f c) (𝓝[<] b) (𝓝 (lowerItinerary f c b)) := by
  let hD := hf.isDecreasingLorenzMap
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  have htend := ((continuous_prefixWord (i + 1)).tendsto _).comp (hD.tendsto_itinerary_nhdsLT hb)
  have hpre : ({prefixWord (lowerItinerary f c b) (i + 1)} : Set (Fin (i + 1) → Sym)) ∈
      𝓝 (prefixWord (lowerItinerary f c b) (i + 1)) :=
    (isOpen_discrete _).mem_nhds rfl
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hb.1).mp (htend hpre)
  rw [nhds_discrete, tendsto_pure]
  filter_upwards [Ioo_mem_nhdsLT (max_lt hb.1 hu)] with b' hb'
  have hb'_Ico : b' ∈ Ico 0 1 := ⟨(le_max_left 0 u).trans hb'.1.le, hb'.2.trans_le hb.2⟩
  have htend_b' := ((continuous_prefixWord (i + 1)).tendsto _).comp
    (hD.tendsto_itinerary_nhdsGT hb'_Ico)
  have hev_b' : ∀ᶠ y in 𝓝[>] b',
      prefixWord (itinerary f c y) (i + 1) = prefixWord (lowerItinerary f c b) (i + 1) := by
    filter_upwards [Ioo_mem_nhdsGT hb'.2] with y hy
    exact hsub ⟨((le_max_right 0 u).trans_lt hb'.1).trans hy.1, hy.2⟩
  have hpref := tendsto_nhds_unique htend_b'
    (tendsto_const_nhds.congr' (hev_b'.mono fun _ h ↦ h.symm))
  exact prefixWord_eq_iff.mp hpref i (Nat.lt_succ_self i)

/-- At every $a \in (0, c]$ and $b \in (c, 1)$, replacing $\tau_f(b+)$ by $\tau_f(b-)$ changes
$\Omega(\tau_f(a-), \cdot)$ by at most a countable set and hence preserves `symEntropy`. -/
theorem symEntropy_omegaSpace_lower_eq_upper (hf : IsExpansiveDecreasingLorenzMap f c)
    {a b : ℝ} (ha : a ∈ Ioc 0 c) (hb : b ∈ Ioo c 1) :
    symEntropy (omegaSpace (lowerItinerary f c a) (lowerItinerary f c b)) =
      symEntropy (omegaSpace (lowerItinerary f c a) (upperItinerary f c b)) := by
  let hD := hf.isDecreasingLorenzMap
  let ba := lowerItinerary f c a
  let bl := lowerItinerary f c b
  let bb := upperItinerary f c b
  have haIcc : a ∈ Icc 0 1 := ⟨ha.1.le, ha.2.trans hD.c_lt_one.le⟩
  have hbIcc : b ∈ Icc 0 1 := ⟨hD.c_pos.le.trans hb.1.le, hb.2.le⟩
  have hle_lb : altLe bl bb := hD.altLe_lower_upper hbIcc
  have hsub : omegaSpace ba bb ⊆ omegaSpace ba bl :=
    omegaSpace_anti_left_mono_right (altLe_refl ba) hle_lb
  have hsdiff : omegaSpace ba bl \ omegaSpace ba bb ⊆ {ω | ∃ m : ℕ, shift m ω = bl} := by
    intro ω ⟨hωL, hωB⟩
    by_cases hbC : b ∈ precriticalSet f c
    · rw [mem_omegaSpace_iff] at hωB
      push Not at hωB
      obtain ⟨m, hma, hmb⟩ := hωB
      let u := shift m ω
      have huL : u ∈ omegaSpace ba bl := mapsTo_shift_omegaSpace ba bl m hωL
      have hbl_le_u : altLe bl u := not_altLt_iff_altLe.mp fun hlt ↦ hωL m ⟨hma, hlt⟩
      have hba_le_kN : altLe ba (kneadingNeg f c) :=
        (hf.twoHoles_bounds ha ⟨le_rfl, hD.c_lt_one⟩).2.2.2.1
      have hkP_lt_bl : altLt (kneadingPos f c) bl :=
        hf.altLt_upper_lower_of_lt hD.c_mem_Icc hbIcc hb.1
      obtain ⟨k, hk⟩ := mem_precriticalSet_iff.mp hbC
      let w := prefixWord (itinerary f c b) k
      have hLU := hD.lower_upper_itinerary_of_mem_precriticalLevel k hk
      rcases Nat.even_or_odd k with he | ho
      · obtain ⟨hL, hU⟩ := hLU.1 he
        have hp_w : prefixWord u k = w := by
          dsimp only [bl, bb] at hbl_le_u
          have hp_eq : prefixWord (lowerItinerary f c b) k = prefixWord (upperItinerary f c b) k :=
            by rw [hL, hU, prefixWord_prependWord, prefixWord_prependWord]
          exact (prefixWord_eq_of_altLe_of_prefixWord_eq hbl_le_u (altLe_of_altLt hmb) hp_eq).trans
            (by rw [hL, prefixWord_prependWord])
        have hu_eq : prependWord w (shift k u) = u := by
          rw [← hp_w, prependWord_prefixWord_shift]
        have hku_ge : altLe (kneadingNeg f c) (shift k u) :=
          (altLe_prependWord_iff_of_even he w _ _).mp (by rwa [← hL, hu_eq])
        have hku_lt : altLt (shift k u) (kneadingPos f c) :=
          (altLt_prependWord_iff_of_even he w _ _).mp (by rwa [← hU, hu_eq])
        have hku_eq : shift k u = kneadingNeg f c := by
          by_contra hne
          have hlt1 : altLt ba (shift k u) :=
            altLt_of_altLe_of_altLt hba_le_kN (altLt_iff_altLe_and_ne.mpr ⟨hku_ge, Ne.symm hne⟩)
          exact huL k ⟨hlt1, altLt_trans hku_lt hkP_lt_bl⟩
        exact ⟨m, by change u = bl; rw [← hu_eq, hku_eq]; exact hL.symm⟩
      · obtain ⟨hL, hU⟩ := hLU.2 ho
        have hp_w : prefixWord u k = w := by
          dsimp only [bl, bb] at hbl_le_u
          have hp_eq : prefixWord (lowerItinerary f c b) k = prefixWord (upperItinerary f c b) k :=
            by rw [hL, hU, prefixWord_prependWord, prefixWord_prependWord]
          exact (prefixWord_eq_of_altLe_of_prefixWord_eq hbl_le_u (altLe_of_altLt hmb) hp_eq).trans
            (by rw [hL, prefixWord_prependWord])
        have hu_eq : prependWord w (shift k u) = u := by
          rw [← hp_w, prependWord_prefixWord_shift]
        have hku_lt : altLt (kneadingNeg f c) (shift k u) :=
          (altLt_prependWord_iff_of_odd ho w _ _).mp (by rwa [← hU, hu_eq])
        have hku_le : altLe (shift k u) (kneadingPos f c) :=
          (altLe_prependWord_iff_of_odd ho w _ _).mp (by rwa [← hL, hu_eq])
        have hku_eq : shift k u = kneadingPos f c := by
          by_contra hne
          have hlt1 : altLt ba (shift k u) := altLt_of_altLe_of_altLt hba_le_kN hku_lt
          exact huL k ⟨hlt1, altLt_trans (altLt_iff_altLe_and_ne.mpr ⟨hku_le, hne⟩) hkP_lt_bl⟩
        exact ⟨m, by change u = bl; rw [← hu_eq, hku_eq]; exact hL.symm⟩
    · have hEq : bl = bb :=
        (hD.lowerItinerary_eq_itinerary ⟨hbIcc, hbC⟩).trans
          (hD.upperItinerary_eq_itinerary ⟨hbIcc, hbC⟩).symm
      exfalso; exact hωB (hEq ▸ hωL)
  have hcnt : (symmDiff (omegaSpace ba bl) (omegaSpace ba bb)).Countable := by
    rw [symmDiff_def, sdiff_eq_empty.mpr hsub, union_empty]
    exact (countable_preimages_shift bl).mono hsdiff
  exact symEntropy_eq_of_countable_symmDiff (isClosed_omegaSpace ba bl)
    (mapsTo_shift_omegaSpace ba bl 1) (isClosed_omegaSpace ba bb)
    (mapsTo_shift_omegaSpace ba bb 1) hcnt

/-- Left-continuity of `survivorEntropy f c a` at every $b \in (c, 1)$ when $a \le c$. -/
theorem continuousWithinAt_survivorEntropy_nhdsLT (hf : IsExpansiveDecreasingLorenzMap f c)
    {a b : ℝ} (ha : a ≤ c) (hb : b ∈ Ioo c 1) :
    ContinuousWithinAt (survivorEntropy f c a) (Iio b) b := by
  by_cases ha0 : a ≤ 0
  · refine ContinuousWithinAt.congr_of_eventuallyEq continuousWithinAt_const ?_
      (hf.survivorEntropy_eq_zero_of_nonpos ha0 ⟨hb.1.le, hb.2⟩)
    filter_upwards [Ioo_mem_nhdsLT hb.1] with b' hb'
    exact hf.survivorEntropy_eq_zero_of_nonpos ha0 ⟨hb'.1.le, hb'.2.trans hb.2⟩
  · have ha_mem : a ∈ Ioc 0 c := ⟨not_le.mp ha0, ha⟩
    have hb_Ico : b ∈ Ico c 1 := ⟨hb.1.le, hb.2⟩
    have hb_Ioc : b ∈ Ioc 0 1 := ⟨hf.isDecreasingLorenzMap.c_pos.trans hb.1, hb.2.le⟩
    let ba := lowerItinerary f c a
    let bl := lowerItinerary f c b
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    have hev_lower : ∀ᶠ b' in 𝓝[<] b,
        survivorEntropy f c a b - ε < survivorEntropy f c a b' := by
      filter_upwards [Ioo_mem_nhdsLT hb.1] with b' hb'
      have hle := hf.survivorEntropy_anti_right ha ⟨hb'.1.le, hb'.2.trans hb.2⟩ hb_Ico hb'.2.le
      linarith
    have husc : ∀ᶠ p : (ℕ → Sym) × (ℕ → Sym) in 𝓝 (ba, bl),
        symEntropy (omegaSpace p.1 p.2) < symEntropy (omegaSpace ba bl) + ε :=
      upperSemicontinuous_symEntropy_omegaSpace (ba, bl) (symEntropy (omegaSpace ba bl) + ε)
        (by linarith)
    have htend_pair : Tendsto (fun b' : ℝ ↦ (ba, upperItinerary f c b')) (𝓝[<] b) (𝓝 (ba, bl)) :=
      tendsto_const_nhds.prodMk_nhds (hf.tendsto_upperItinerary_nhdsLT hb_Ioc)
    have hev_upper : ∀ᶠ b' in 𝓝[<] b,
        survivorEntropy f c a b' < survivorEntropy f c a b + ε := by
      filter_upwards [Ioo_mem_nhdsLT hb.1, htend_pair husc] with b' hb' hlt
      have hb'_Ico : b' ∈ Ico c 1 := ⟨hb'.1.le, hb'.2.trans hb.2⟩
      rw [(hf.survivorEntropy_eq_symEntropy_and_negDoubling ha_mem hb'_Ico).1,
        (hf.survivorEntropy_eq_symEntropy_and_negDoubling ha_mem hb_Ico).1,
        ← hf.symEntropy_omegaSpace_lower_eq_upper ha_mem hb]
      exact hlt
    filter_upwards [hev_lower, hev_upper] with b' hlo hup
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩

/-! ### 3. Right-continuity on `[c, 1)` -/

/-- For any $b \in [0, 1)$, `upperItinerary f c` converges along `𝓝[>] b` to
`upperItinerary f c b`. -/
theorem tendsto_upperItinerary_nhdsGT (hf : IsExpansiveDecreasingLorenzMap f c)
    {b : ℝ} (hb : b ∈ Ico 0 1) :
    Tendsto (upperItinerary f c) (𝓝[>] b) (𝓝 (upperItinerary f c b)) := by
  let hD := hf.isDecreasingLorenzMap
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  obtain ⟨δ, hδ, hbδ, w, hw⟩ := hD.exists_Ioo_right_prefixWord_const hb (i + 1)
  have h_eval : ∀ z ∈ Ico b (b + δ), prefixWord (upperItinerary f c z) (i + 1) = w := by
    intro z hz
    have hzIco : z ∈ Ico 0 1 := ⟨hb.1.trans hz.1, hz.2.trans_le hbδ⟩
    have htend := ((continuous_prefixWord (i + 1)).tendsto _).comp
      (hD.tendsto_itinerary_nhdsGT hzIco)
    have hev : ∀ᶠ y in 𝓝[>] z, prefixWord (itinerary f c y) (i + 1) = w := by
      filter_upwards [Ioo_mem_nhdsGT hz.2] with y hy
      exact hw y ⟨hz.1.trans_lt hy.1, hy.2⟩
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  rw [nhds_discrete, tendsto_pure]
  filter_upwards [Ioo_mem_nhdsGT (by linarith : b < b + δ)] with b' hb'
  have heq := (h_eval b' ⟨hb'.1.le, hb'.2⟩).trans (h_eval b ⟨le_rfl, by linarith⟩).symm
  exact prefixWord_eq_iff.mp heq i (Nat.lt_succ_self i)

/-- Strict right-continuity of `survivorEntropy f c a` at every $b \in [c, 1)$ when $a \le c$. -/
theorem continuousWithinAt_survivorEntropy_nhdsGT (hf : IsExpansiveDecreasingLorenzMap f c)
    {a b : ℝ} (ha : a ≤ c) (hb : b ∈ Ico c 1) :
    ContinuousWithinAt (survivorEntropy f c a) (Ioi b) b := by
  by_cases ha0 : a ≤ 0
  · refine continuousWithinAt_const.congr_of_eventuallyEq ?_
      (hf.survivorEntropy_eq_zero_of_nonpos ha0 hb)
    filter_upwards [Ioo_mem_nhdsGT hb.2] with b' hb'
    exact hf.survivorEntropy_eq_zero_of_nonpos ha0 ⟨hb.1.trans hb'.1.le, hb'.2⟩
  · let hD := hf.isDecreasingLorenzMap
    have ha_mem : a ∈ Ioc 0 c := ⟨not_le.mp ha0, ha⟩
    let ba := lowerItinerary f c a
    let bb := upperItinerary f c b
    have hba0 : ba 0 = .one := hD.lowerItinerary_zero_eq_one ha_mem
    have hbb0 : bb 0 = .two := hD.upperItinerary_zero_eq_two hb
    have hbIco0 : b ∈ Ico 0 1 := ⟨hD.c_pos.le.trans hb.1, hb.2⟩
    have hbIcc : b ∈ Icc 0 1 := ⟨hbIco0.1, hb.2.le⟩
    have htend_upp : Tendsto (upperItinerary f c) (𝓝[>] b) (𝓝 bb) :=
      hf.tendsto_upperItinerary_nhdsGT hbIco0
    have hev_lt : ∀ᶠ b' in 𝓝[>] b, upperItinerary f c b' ∈ {y : ℕ → Sym | altLt bb y} := by
      filter_upwards [Ioo_mem_nhdsGT hb.2] with b' hb'
      have hb'Icc : b' ∈ Icc 0 1 := ⟨hbIcc.1.trans hb'.1.le, hb'.2.le⟩
      exact altLt_of_altLt_of_altLe (hf.altLt_upper_lower_of_lt hbIcc hb'Icc hb'.1)
        (hD.altLe_lower_upper hb'Icc)
    have htend_within : Tendsto (upperItinerary f c) (𝓝[>] b) (𝓝[{y | altLt bb y}] bb) :=
      tendsto_nhdsWithin_iff.mpr ⟨htend_upp, hev_lt⟩
    have hsym_cont : ContinuousWithinAt
        (fun b' ↦ symEntropy (omegaSpace ba (upperItinerary f c b'))) (Ioi b) b :=
      (continuousWithinAt_symEntropy_omegaSpace_right_altLt hba0 hbb0).tendsto.comp htend_within
    refine hsym_cont.congr_of_eventuallyEq ?_
      (hf.survivorEntropy_eq_symEntropy_and_negDoubling ha_mem hb).1
    filter_upwards [Ioo_mem_nhdsGT hb.2] with b' hb'
    exact (hf.survivorEntropy_eq_symEntropy_and_negDoubling ha_mem
      ⟨hb.1.trans hb'.1.le, hb'.2⟩).1

/-- Closed right-continuity `ContinuousWithinAt (survivorEntropy f c a) (Ici b) b` at every
$b \in [c, 1)$ when $a \le c$. -/
theorem continuousWithinAt_survivorEntropy_Ici (hf : IsExpansiveDecreasingLorenzMap f c)
    {a b : ℝ} (ha : a ≤ c) (hb : b ∈ Ico c 1) :
    ContinuousWithinAt (survivorEntropy f c a) (Ici b) b :=
  continuousWithinAt_Ioi_iff_Ici.mp (hf.continuousWithinAt_survivorEntropy_nhdsGT ha hb)

/-! ### 4. Main continuity theorem and reflected left-endpoint continuity -/

/-- Continuity of survivor topological entropy (`\label{continuity}`, [Raith 1994, Cor. 1.1]):
for every topologically expansive decreasing Lorenz map $f$ with critical point $c$ and fixed
$a \le c$, the map $b \mapsto h_{\mathrm{top}}(S_f(a, b))$ is continuous on $[c, 1)$. -/
theorem continuousOn_survivorEntropy_right (hf : IsExpansiveDecreasingLorenzMap f c)
    {a : ℝ} (ha : a ≤ c) :
    ContinuousOn (survivorEntropy f c a) (Ico c 1) := by
  intro b hb
  rcases hb.1.eq_or_lt with hcb | hcb
  · subst hcb
    exact (hf.continuousWithinAt_survivorEntropy_Ici ha hb).mono Ico_subset_Ici_self
  · have hL : ContinuousWithinAt (survivorEntropy f c a) (Iic b) b :=
      continuousWithinAt_Iio_iff_Iic.mp
        (hf.continuousWithinAt_survivorEntropy_nhdsLT ha ⟨hcb, hb.2⟩)
    have hR : ContinuousWithinAt (survivorEntropy f c a) (Ici b) b :=
      hf.continuousWithinAt_survivorEntropy_Ici ha hb
    have hU : ContinuousWithinAt (survivorEntropy f c a) (Iic b ∪ Ici b) b := hL.union hR
    rw [Set.Iic_union_Ici, continuousWithinAt_univ] at hU
    exact hU.continuousWithinAt

/-- Fixed-right-endpoint monotonicity of survivor entropy: for every $f \in \mathrm{EDLM}$ and
fixed $b \in [c, 1)$, the map $a \mapsto h_{\mathrm{top}}(S_f(a, b))$ is monotone nondecreasing
on $(-\infty, c]$. -/
theorem monotoneOn_survivorEntropy_left (hf : IsExpansiveDecreasingLorenzMap f c)
    {b : ℝ} (hb : b ∈ Ico c 1) :
    MonotoneOn (fun a ↦ survivorEntropy f c a b) (Iic c) := by
  intro a₁ ha₁ a₂ ha₂ h12
  dsimp only
  by_cases ha₁0 : a₁ ≤ 0
  · rw [hf.survivorEntropy_eq_zero_of_nonpos ha₁0 hb]
    by_cases ha₂0 : a₂ ≤ 0
    · rw [hf.survivorEntropy_eq_zero_of_nonpos ha₂0 hb]
    · have ha₂_mem : a₂ ∈ Ioc 0 c := ⟨not_le.mp ha₂0, ha₂⟩
      rw [(hf.survivorEntropy_eq_symEntropy_and_negDoubling ha₂_mem hb).1]
      exact symEntropy_nonneg (omegaSpace_nonempty _ _)
  · have ha₂_pos : 0 < a₂ := (not_le.mp ha₁0).trans_le h12
    have h1b : 1 - b ≤ 1 - c := by linarith [hb.1]
    have h1a₂ : 1 - a₂ ∈ Ico (1 - c) 1 := ⟨by linarith [mem_Iic.mp ha₂], by linarith⟩
    have h1a₁ : 1 - a₁ ∈ Ico (1 - c) 1 :=
      ⟨by linarith [mem_Iic.mp ha₁], by linarith [not_le.mp ha₁0]⟩
    rw [← hf.isDecreasingLorenzMap.survivorEntropy_reflectedDLM a₁ b,
      ← hf.isDecreasingLorenzMap.survivorEntropy_reflectedDLM a₂ b]
    exact hf.reflected.survivorEntropy_anti_right h1b h1a₂ h1a₁ (by linarith)

/-- Fixed-right-endpoint continuity of survivor entropy via reflection symmetry: for every
$f \in \mathrm{EDLM}$ and fixed $b \in [c, 1)$, the map $a \mapsto h_{\mathrm{top}}(S_f(a, b))$
is continuous on $(0, c]$. -/
theorem continuousOn_survivorEntropy_left (hf : IsExpansiveDecreasingLorenzMap f c)
    {b : ℝ} (hb : b ∈ Ico c 1) :
    ContinuousOn (fun a ↦ survivorEntropy f c a b) (Ioc 0 c) := by
  have hcont : ContinuousOn (survivorEntropy (reflectedDLM f) (1 - c) (1 - b)) (Ico (1 - c) 1) :=
    hf.reflected.continuousOn_survivorEntropy_right (by linarith [hb.1])
  have hcomp : ContinuousOn
      (fun a ↦ survivorEntropy (reflectedDLM f) (1 - c) (1 - b) (unitReflect a)) (Ioc 0 c) :=
    hcont.comp continuous_unitReflect.continuousOn fun a ha ↦
      ⟨by simp only [unitReflect_apply]; linarith [ha.2],
        by simp only [unitReflect_apply]; linarith [ha.1]⟩
  refine hcomp.congr fun a _ ↦ ?_
  exact (hf.isDecreasingLorenzMap.survivorEntropy_reflectedDLM a b).symm

end IsExpansiveDecreasingLorenzMap

/-- Continuity of negative-doubling survivor entropy $b \mapsto h_{\mathrm{top}}(S_{-2}(a, b))$ on
$[1 / 2, 1)$ for every fixed $a \le 1 / 2$. -/
theorem continuousOn_survivorEntropy_negDoublingMap_right {a : ℝ} (ha : a ≤ 1 / 2) :
    ContinuousOn (survivorEntropy negDoublingMap (1 / 2) a) (Ico (1 / 2) 1) :=
  isExpansiveDecreasingLorenzMap_negDoublingMap.continuousOn_survivorEntropy_right ha

/-- Continuity of the negative-doubling survivor Hausdorff dimension function
$b \mapsto \eta(a, b) = \dim_{\mathrm{H}} S_{-2}(a, b)$ on $[1 / 2, 1)$ for $a \in (0, 1 / 2]$. -/
theorem continuousOn_survivorDim_right {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) (1 / 2)) :
    ContinuousOn (survivorDim a) (Ico (1 / 2) 1) := by
  have hcont := (continuousOn_survivorEntropy_negDoublingMap_right ha.2).div_const (Real.log 2)
  exact hcont.congr fun b hb ↦ survivorDim_eq_survivorEntropy_div_log_two ha hb

/-- Continuity of negative-doubling survivor entropy $a \mapsto h_{\mathrm{top}}(S_{-2}(a, b))$ on
$(0, 1 / 2]$ for every fixed $b \in [1 / 2, 1)$. -/
theorem continuousOn_survivorEntropy_negDoublingMap_left {b : ℝ} (hb : b ∈ Ico (1 / 2) 1) :
    ContinuousOn (fun a ↦ survivorEntropy negDoublingMap (1 / 2) a b) (Ioc 0 (1 / 2)) :=
  isExpansiveDecreasingLorenzMap_negDoublingMap.continuousOn_survivorEntropy_left hb

/-- Continuity of the negative-doubling survivor Hausdorff dimension function
$a \mapsto \eta(a, b) = \dim_{\mathrm{H}} S_{-2}(a, b)$ on $(0, 1 / 2]$ for
$b \in [1 / 2, 1)$. -/
theorem continuousOn_survivorDim_left {b : ℝ} (hb : b ∈ Ico (1 / 2) 1) :
    ContinuousOn (fun a ↦ survivorDim a b) (Ioc 0 (1 / 2)) := by
  have h1b : 1 - b ∈ Ioc (0 : ℝ) (1 / 2) := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have hcont : ContinuousOn (fun a ↦ survivorDim (1 - b) (unitReflect a)) (Ioc 0 (1 / 2)) :=
    (continuousOn_survivorDim_right h1b).comp continuous_unitReflect.continuousOn fun a ha ↦
      ⟨by simp only [unitReflect_apply]; linarith [ha.2],
        by simp only [unitReflect_apply]; linarith [ha.1]⟩
  exact hcont.congr fun a _ ↦ (survivorDim_reflect a b).symm

end Papers.arxiv_2610_03327

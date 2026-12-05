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

public import Papers.arxiv_2610_03327.LorenzDefs

/-!
# Alternating-Order Monotonicity, Upward Jump, and General Kneading Space Equality

This module proves, in Lean with standard axioms, the symbolic order-preservation and kneading
theorems for general and topologically expansive decreasing Lorenz maps: monotonicity of
itineraries and one-sided itinerary limits in the alternating order, strict monotonicity for
expansive decreasing Lorenz maps, the upward jump ordering $\sigma(k_-(f)) \prec \sigma(k_+(f))$,
necessity of decreasing-admissibility for expansive decreasing Lorenz maps, weak-admissibility of
$(k_-(f), k_+(f))$, and the full identification $\Omega(f) = \Omega(k_-, k_+)$ for every decreasing
Lorenz map.

## Main declarations

* `Papers.arxiv_2610_03327.IsDecreasingLorenzMap.altLe_itinerary_of_le`,
  `IsDecreasingLorenzMap.altLe_lower_upper`, `IsDecreasingLorenzMap.altLe_upper_lower_of_lt`:
  monotonicity of itineraries and one-sided itinerary limits in the alternating order.
* `Papers.arxiv_2610_03327.IsDecreasingLorenzMap.shift_one_mem_kneadingSpace`,
  `IsDecreasingLorenzMap.isWeakAdmissible`,
  `IsDecreasingLorenzMap.kneadingSpace_eq_omegaSpace`: shift invariance of $\Omega(f)$,
  weak-admissibility of $(k_-, k_+)$, and $\Omega(f) = \Omega(k_-, k_+)$ for all decreasing Lorenz
  maps.
* `Papers.arxiv_2610_03327.IsExpansiveDecreasingLorenzMap.altLt_upper_lower_of_lt`,
  `IsExpansiveDecreasingLorenzMap.altLt_shift_kneading`,
  `IsExpansiveDecreasingLorenzMap.isDecreasingAdmissible`: strict monotonicity, the upward jump
  ordering $\sigma(k_-(f)) \prec \sigma(k_+(f))$, and decreasing-admissibility for topologically
  expansive decreasing Lorenz maps.

## Source correspondence

* `revised.tex` (`arXiv:2610.03327`):
  - Section 1.2 (`\label{thm:dlm-hole}` converse): `IsDecreasingLorenzMap.isWeakAdmissible`,
    `IsDecreasingLorenzMap.kneadingSpace_eq_omegaSpace`.
  - Section 3.2:
    `IsExpansiveDecreasingLorenzMap.altLt_shift_kneading`,
    `IsExpansiveDecreasingLorenzMap.isDecreasingAdmissible`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_03327

open Filter Function Set SymbolicDynamics.FullShift
open scoped Topology

namespace IsDecreasingLorenzMap

variable {f : ℝ → ℝ} {c : ℝ}

private theorem altWordLe_prefixWord_itinerary_of_le (hf : IsDecreasingLorenzMap f c) :
    ∀ n : ℕ, ∀ {x y : ℝ},
      x ∈ Icc 0 1 \ precriticalSet f c → y ∈ Icc 0 1 \ precriticalSet f c →
      x ≤ y → altWordLe (prefixWord (itinerary f c x) n) (prefixWord (itinerary f c y) n)
  | 0, _, _, _, _, _ => Or.inl (funext fun i ↦ Fin.elim0 i)
  | n + 1, x, y, hx, hy, hxy => by
    by_cases heq0 : itinerary f c x 0 = itinerary f c y 0
    · have hx_ne : x ≠ c := fun h ↦ by
        apply hx.2
        rw [mem_precriticalSet_iff]
        exact ⟨0, by rw [hf.precriticalLevel_zero, mem_singleton_iff]; exact h⟩
      have hy_ne : y ≠ c := fun h ↦ by
        apply hy.2
        rw [mem_precriticalSet_iff]
        exact ⟨0, by rw [hf.precriticalLevel_zero, mem_singleton_iff]; exact h⟩
      have hsame : (x < c ∧ y < c) ∨ (c < x ∧ c < y) := by
        rcases lt_or_gt_of_ne hx_ne with hxc | hxc <;>
          rcases lt_or_gt_of_ne hy_ne with hyc | hyc
        · exact Or.inl ⟨hxc, hyc⟩
        · have h1 := (@itinerary_zero_eq_one_iff f c x).mpr hxc
          have h2 := (@itinerary_zero_eq_two_iff f c y).mpr hyc.le
          rw [h1, h2] at heq0; cases heq0
        · have h1 := (@itinerary_zero_eq_two_iff f c x).mpr hxc.le
          have h2 := (@itinerary_zero_eq_one_iff f c y).mpr hyc
          rw [h1, h2] at heq0; cases heq0
        · exact Or.inr ⟨hxc, hyc⟩
      have hfy_le_fx : f y ≤ f x := by
        rcases hsame with ⟨hxc, hyc⟩ | ⟨hxc, hyc⟩
        · exact hf.strictAntiOn_left.antitoneOn ⟨hx.1.1, hxc⟩ ⟨hy.1.1, hyc⟩ hxy
        · exact hf.strictAntiOn_right.antitoneOn ⟨hxc, hx.1.2⟩ ⟨hyc, hy.1.2⟩ hxy
      have hfx_not : f x ∈ Icc 0 1 \ precriticalSet f c :=
        ⟨hf.mapsTo hx.1, (hf.mem_precriticalSet_iff_of_ne hx.1 hx_ne).not.mp hx.2⟩
      have hfy_not : f y ∈ Icc 0 1 \ precriticalSet f c :=
        ⟨hf.mapsTo hy.1, (hf.mem_precriticalSet_iff_of_ne hy.1 hy_ne).not.mp hy.2⟩
      have ih := hf.altWordLe_prefixWord_itinerary_of_le n hfy_not hfx_not hfy_le_fx
      rw [altWordLe_iff_altLe_prependWord _ _ eZero] at ih ⊢
      have hL : prependWord (prefixWord (itinerary f c x) (n + 1)) eZero =
          consSym (itinerary f c x 0)
            (prependWord (prefixWord (itinerary f c (f x)) n) eZero) := by
        rw [prependWord_succ_consSym]
        exact congrArg (fun w ↦ consSym (itinerary f c x 0) (prependWord w eZero))
          (funext fun i ↦ by
            change itinerary f c x (i.1 + 1) = itinerary f c (f x) i.1
            rw [← shift_one_itinerary, shift_apply, add_comm])
      have hR : prependWord (prefixWord (itinerary f c y) (n + 1)) eZero =
          consSym (itinerary f c x 0)
            (prependWord (prefixWord (itinerary f c (f y)) n) eZero) := by
        rw [prependWord_succ_consSym, heq0]
        exact congrArg (fun w ↦ consSym (itinerary f c y 0) (prependWord w eZero))
          (funext fun i ↦ by
            change itinerary f c y (i.1 + 1) = itinerary f c (f y) i.1
            rw [← shift_one_itinerary, shift_apply, add_comm])
      rw [hL, hR, altLe_consSym_iff]
      exact ih
    · have h0x : itinerary f c x 0 = .one := by
        rcases Sym.eq_one_or_eq_two (itinerary f c x 0) with hx0 | hx0
        · exact hx0
        · exfalso
          have hy0 : itinerary f c y 0 = .one :=
            Sym.ne_two_iff_eq_one.mp (fun h ↦ heq0 (hx0.trans h.symm))
          linarith [itinerary_zero_eq_two_iff.mp hx0, itinerary_zero_eq_one_iff.mp hy0]
      have h0y : itinerary f c y 0 = .two :=
        Sym.ne_one_iff_eq_two.mp (fun h ↦ heq0 (h0x.trans h.symm))
      rw [altWordLe_iff_altLe_prependWord _ _ eZero]
      exact altLe_of_altLt (altLt_of_head_one_two
        (by rw [prependWord_lt _ _ (Nat.zero_lt_succ n), prefixWord_apply]; exact h0x)
        (by rw [prependWord_lt _ _ (Nat.zero_lt_succ n), prefixWord_apply]; exact h0y))

/-- For points outside $C(f)$, $x \le y$ implies `altLe (itinerary f c x) (itinerary f c y)`. -/
theorem altLe_itinerary_of_le (hf : IsDecreasingLorenzMap f c) {x y : ℝ}
    (hx : x ∈ Icc 0 1 \ precriticalSet f c) (hy : y ∈ Icc 0 1 \ precriticalSet f c)
    (hxy : x ≤ y) : altLe (itinerary f c x) (itinerary f c y) := by
  by_contra hlt_n
  rw [not_altLe_iff_altLt] at hlt_n
  obtain ⟨k, _, hk⟩ := hlt_n
  have hne : itinerary f c y k ≠ itinerary f c x k := by
    rcases hk with ⟨_, hlt'⟩ | ⟨_, hlt'⟩
    · exact hlt'.ne
    · exact hlt'.ne'
  have hw_lt := altWordLt_prefixWord_of_lt ⟨k, ‹_›, hk⟩ (Nat.lt_succ_self k) hne
  have hw_le := hf.altWordLe_prefixWord_itinerary_of_le (k + 1) hx hy hxy
  exact altWordLt_irrefl _ (altWordLt_of_altWordLt_of_altWordLe hw_lt hw_le)

/-- General DLM monotonicity at a single point: $\tau_f(x-) \preceq \tau_f(x+)$
for $x \in [0, 1]$. -/
theorem altLe_lower_upper (hf : IsDecreasingLorenzMap f c) {x : ℝ} (hx : x ∈ Icc 0 1) :
    altLe (lowerItinerary f c x) (upperItinerary f c x) := by
  by_contra hlt_n
  rw [not_altLe_iff_altLt] at hlt_n
  obtain ⟨k, hpref, hk⟩ := hlt_n
  have hlt_w : altLt (upperItinerary f c x) (lowerItinerary f c x) := ⟨k, hpref, hk⟩
  have hne : upperItinerary f c x k ≠ lowerItinerary f c x k := by
    rcases hk with ⟨_, hlt'⟩ | ⟨_, hlt'⟩ <;> [exact hlt'.ne; exact hlt'.ne']
  have hw_lt := altWordLt_prefixWord_of_lt hlt_w (Nat.lt_succ_self k) hne
  rcases hx.1.eq_or_lt with h0 | hx_pos
  · subst h0
    have heq : lowerItinerary f c 0 = upperItinerary f c 0 := by
      rw [hf.lowerItinerary_zero, hf.upperItinerary_zero]
    rw [heq] at hlt_w
    exact altLt_irrefl _ hlt_w
  · rcases hx.2.eq_or_lt with h1 | hx_lt
    · subst h1
      have heq : lowerItinerary f c 1 = upperItinerary f c 1 := by
        rw [hf.lowerItinerary_one, hf.upperItinerary_one]
      rw [heq] at hlt_w
      exact altLt_irrefl _ hlt_w
    · obtain ⟨y₁, hy₁, hy₁_pref⟩ :=
        hf.exists_mem_Ioo_sdiff_prefixWord_lower ⟨hx_pos, hx.2⟩ (k + 1)
      obtain ⟨y₂, hy₂, hy₂_pref⟩ :=
        hf.exists_mem_Ioo_sdiff_prefixWord_upper ⟨hx.1, hx_lt⟩ (k + 1)
      have hy₁_in : y₁ ∈ Icc 0 1 \ precriticalSet f c :=
        ⟨⟨hy₁.1.1.le, hy₁.1.2.le.trans hx.2⟩, hy₁.2⟩
      have hy₂_in : y₂ ∈ Icc 0 1 \ precriticalSet f c :=
        ⟨⟨hx.1.trans hy₂.1.1.le, hy₂.1.2.le⟩, hy₂.2⟩
      have hw_le := altWordLe_prefixWord_of_altLe
        (hf.altLe_itinerary_of_le hy₁_in hy₂_in (hy₁.1.2.trans hy₂.1.1).le) (k + 1)
      rw [hy₁_pref, hy₂_pref] at hw_le
      exact altWordLt_irrefl _ (altWordLt_of_altWordLt_of_altWordLe hw_lt hw_le)

/-- General DLM monotonicity between distinct points: for $x < y$ in $[0, 1]$,
$\tau_f(x+) \preceq \tau_f(y-)$. -/
theorem altLe_upper_lower_of_lt (hf : IsDecreasingLorenzMap f c) {x y : ℝ}
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (hxy : x < y) :
    altLe (upperItinerary f c x) (lowerItinerary f c y) := by
  by_contra hlt_n
  rw [not_altLe_iff_altLt] at hlt_n
  obtain ⟨k, hpref, hk⟩ := hlt_n
  have hlt_w : altLt (lowerItinerary f c y) (upperItinerary f c x) := ⟨k, hpref, hk⟩
  have hne : lowerItinerary f c y k ≠ upperItinerary f c x k := by
    rcases hk with ⟨_, hlt'⟩ | ⟨_, hlt'⟩ <;> [exact hlt'.ne; exact hlt'.ne']
  have hw_lt := altWordLt_prefixWord_of_lt hlt_w (Nat.lt_succ_self k) hne
  have htend_x : Tendsto (itinerary f c) (𝓝[>] x) (𝓝 (upperItinerary f c x)) :=
    hf.tendsto_itinerary_nhdsGT ⟨hx.1, hxy.trans_le hy.2⟩
  have htend_y : Tendsto (itinerary f c) (𝓝[<] y) (𝓝 (lowerItinerary f c y)) :=
    hf.tendsto_itinerary_nhdsLT ⟨hx.1.trans_lt hxy, hy.2⟩
  have hpre_x : (fun u ↦ prefixWord u (k + 1)) ⁻¹' {prefixWord (upperItinerary f c x) (k + 1)} ∈
      𝓝 (upperItinerary f c x) :=
    ((isOpen_discrete _).preimage (continuous_prefixWord (k + 1))).mem_nhds rfl
  have hpre_y : (fun u ↦ prefixWord u (k + 1)) ⁻¹' {prefixWord (lowerItinerary f c y) (k + 1)} ∈
      𝓝 (lowerItinerary f c y) :=
    ((isOpen_discrete _).preimage (continuous_prefixWord (k + 1))).mem_nhds rfl
  obtain ⟨u₁, hu₁, hsub₁⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hxy).mp (htend_x hpre_x)
  obtain ⟨u₂, hu₂, hsub₂⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hxy).mp (htend_y hpre_y)
  let m := (x + y) / 2
  have hxm : x < m := by dsimp [m]; linarith
  have hmy : m < y := by dsimp [m]; linarith
  obtain ⟨z₁, hz₁, hz₁_not⟩ := hf.nonempty_Ioo_sdiff_precriticalSet (lt_min hxm hu₁)
  obtain ⟨z₂, hz₂, hz₂_not⟩ := hf.nonempty_Ioo_sdiff_precriticalSet (max_lt hmy hu₂)
  have hz₁_pref : prefixWord (itinerary f c z₁) (k + 1) =
      prefixWord (upperItinerary f c x) (k + 1) :=
    hsub₁ ⟨hz₁.1, hz₁.2.trans_le (min_le_right _ _)⟩
  have hz₂_pref : prefixWord (itinerary f c z₂) (k + 1) =
      prefixWord (lowerItinerary f c y) (k + 1) :=
    hsub₂ ⟨(le_max_right _ _).trans_lt hz₂.1, hz₂.2⟩
  have hz₁_in : z₁ ∈ Icc 0 1 \ precriticalSet f c :=
    ⟨⟨hx.1.trans hz₁.1.le, (hz₁.2.trans_le (min_le_left _ _)).le.trans (hmy.le.trans hy.2)⟩,
      hz₁_not⟩
  have hz₂_in : z₂ ∈ Icc 0 1 \ precriticalSet f c :=
    ⟨⟨hx.1.trans (hxm.le.trans ((le_max_left _ _).trans hz₂.1.le)), hz₂.2.le.trans hy.2⟩,
      hz₂_not⟩
  have hz₁₂ : z₁ ≤ z₂ :=
    (hz₁.2.trans_le (min_le_left _ _)).le.trans ((le_max_left _ _).trans hz₂.1.le)
  have hw_le := altWordLe_prefixWord_of_altLe (hf.altLe_itinerary_of_le hz₁_in hz₂_in hz₁₂) (k + 1)
  rw [hz₁_pref, hz₂_pref] at hw_le
  exact altWordLt_irrefl _ (altWordLt_of_altWordLt_of_altWordLe hw_lt hw_le)

/-- Any realized one-sided itinerary beginning with `.one` satisfies $\omega \preceq k_-(f)$. -/
theorem altLe_kneadingNeg_of_zero_eq_one (hf : IsDecreasingLorenzMap f c) {x : ℝ}
    (hx : x ∈ Icc 0 1) {ω : ℕ → Sym} (hω : ω = lowerItinerary f c x ∨ ω = upperItinerary f c x)
    (h0 : ω 0 = .one) : altLe ω (kneadingNeg f c) := by
  rcases lt_trichotomy x c with hxc | rfl | hxc
  · have hle := hf.altLe_upper_lower_of_lt hx hf.c_mem_Icc hxc
    rcases hω with rfl | rfl
    · exact altLe_trans (hf.altLe_lower_upper hx) hle
    · exact hle
  · rcases hω with rfl | rfl
    · exact altLe_refl _
    · rw [← kneadingPos_def, hf.kneadingPos_zero] at h0; cases h0
  · rcases hω with rfl | rfl
    · rw [hf.lowerItinerary_zero_eq_two ⟨hxc, hx.2⟩] at h0; cases h0
    · by_cases hx1 : x = 1
      · subst hx1; rw [hf.upperItinerary_one, eOne_zero] at h0; cases h0
      · rw [hf.upperItinerary_zero_eq_two ⟨hxc.le, lt_of_le_of_ne hx.2 hx1⟩] at h0; cases h0

/-- Any realized one-sided itinerary beginning with `.two` satisfies $k_+(f) \preceq \omega$. -/
theorem kneadingPos_altLe_of_zero_eq_two (hf : IsDecreasingLorenzMap f c) {x : ℝ}
    (hx : x ∈ Icc 0 1) {ω : ℕ → Sym} (hω : ω = lowerItinerary f c x ∨ ω = upperItinerary f c x)
    (h0 : ω 0 = .two) : altLe (kneadingPos f c) ω := by
  rcases lt_trichotomy x c with hxc | rfl | hxc
  · rcases hω with rfl | rfl
    · by_cases hx0 : x = 0
      · subst hx0; rw [hf.lowerItinerary_zero, eZero_zero] at h0; cases h0
      · rw [hf.lowerItinerary_zero_eq_one ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), hxc.le⟩] at h0
        cases h0
    · rw [hf.upperItinerary_zero_eq_one ⟨hx.1, hxc⟩] at h0; cases h0
  · rcases hω with rfl | rfl
    · rw [← kneadingNeg_def, hf.kneadingNeg_zero] at h0; cases h0
    · exact altLe_refl _
  · have hle := hf.altLe_upper_lower_of_lt hf.c_mem_Icc hx hxc
    rcases hω with rfl | rfl
    · exact hle
    · exact altLe_trans hle (hf.altLe_lower_upper hx)

/-- Every element of `kneadingSpace f c` avoids the open gap $(k_-, k_+)$. -/
theorem not_inAltIoo_of_mem_kneadingSpace (hf : IsDecreasingLorenzMap f c) {ω : ℕ → Sym}
    (hω : ω ∈ kneadingSpace f c) : ¬ inAltIoo (kneadingNeg f c) (kneadingPos f c) ω := by
  obtain ⟨x, hx, hωx⟩ := hω
  rintro ⟨h1, h2⟩
  rcases Sym.eq_one_or_eq_two (ω 0) with h0 | h0
  · exact not_altLe_iff_altLt.mpr h1 (hf.altLe_kneadingNeg_of_zero_eq_one hx hωx h0)
  · exact not_altLe_iff_altLt.mpr h2 (hf.kneadingPos_altLe_of_zero_eq_two hx hωx h0)

/-- `kneadingSpace f c` is invariant under `shift 1`. -/
theorem shift_one_mem_kneadingSpace (hf : IsDecreasingLorenzMap f c) {ω : ℕ → Sym}
    (hω : ω ∈ kneadingSpace f c) : shift 1 ω ∈ kneadingSpace f c := by
  obtain ⟨x, hx, rfl | rfl⟩ := hω
  · rcases hx.1.eq_or_lt with rfl | hx_pos
    · rw [hf.lowerItinerary_zero, shift_one_eZero]
      exact ⟨1, ⟨zero_le_one, le_rfl⟩, Or.inl hf.lowerItinerary_one.symm⟩
    · rcases hx.2.eq_or_lt with rfl | hx_lt
      · rw [hf.lowerItinerary_one, shift_one_eOne]
        exact ⟨0, ⟨le_rfl, zero_le_one⟩, Or.inl hf.lowerItinerary_zero.symm⟩
      · by_cases hxc : x = c
        · subst hxc
          rw [← kneadingNeg_def, ← hf.upperItinerary_limLeft_eq_shift_kneadingNeg]
          exact hf.upperItinerary_mem_kneadingSpace hf.limLeft_mem_Icc
        · rw [← hf.upperItinerary_apply_eq_shift_lower ⟨hx_pos, hx_lt⟩ hxc]
          exact hf.upperItinerary_mem_kneadingSpace (hf.mapsTo hx)
  · rcases hx.1.eq_or_lt with rfl | hx_pos
    · rw [hf.upperItinerary_zero, shift_one_eZero]
      exact ⟨1, ⟨zero_le_one, le_rfl⟩, Or.inl hf.lowerItinerary_one.symm⟩
    · rcases hx.2.eq_or_lt with rfl | hx_lt
      · rw [hf.upperItinerary_one, shift_one_eOne]
        exact ⟨0, ⟨le_rfl, zero_le_one⟩, Or.inl hf.lowerItinerary_zero.symm⟩
      · by_cases hxc : x = c
        · subst hxc
          rw [← kneadingPos_def, ← hf.lowerItinerary_limRight_eq_shift_kneadingPos]
          exact hf.lowerItinerary_mem_kneadingSpace hf.limRight_mem_Icc
        · rw [← hf.lowerItinerary_apply_eq_shift_upper ⟨hx_pos, hx_lt⟩ hxc]
          exact hf.lowerItinerary_mem_kneadingSpace (hf.mapsTo hx)

/-- `kneadingSpace f c` is contained in `omegaSpace (kneadingNeg f c) (kneadingPos f c)`. -/
theorem kneadingSpace_subset_omegaSpace (hf : IsDecreasingLorenzMap f c) :
    kneadingSpace f c ⊆ omegaSpace (kneadingNeg f c) (kneadingPos f c) := by
  intro ω hω n
  have hn : shift n ω ∈ kneadingSpace f c := by
    induction n generalizing ω with
    | zero => simpa using hω
    | succ n ih =>
      rw [shift_add]
      exact hf.shift_one_mem_kneadingSpace (ih hω)
  exact hf.not_inAltIoo_of_mem_kneadingSpace hn

/-- For any decreasing Lorenz map, $(k_-(f), k_+(f))$ is weak-admissible. -/
theorem isWeakAdmissible (hf : IsDecreasingLorenzMap f c) :
    IsWeakAdmissible (kneadingNeg f c) (kneadingPos f c) :=
  ⟨hf.kneadingSpace_subset_omegaSpace hf.kneadingNeg_mem_kneadingSpace,
    hf.kneadingSpace_subset_omegaSpace hf.kneadingPos_mem_kneadingSpace⟩

/-- Converse inclusion for any decreasing Lorenz map (`\label{thm:dlm-hole}` converse):
$\Omega(k_-, k_+) \subseteq \Omega(f)$, hence $\Omega(f) = \Omega(k_-, k_+)$. -/
theorem kneadingSpace_eq_omegaSpace (hf : IsDecreasingLorenzMap f c) :
    kneadingSpace f c = omegaSpace (kneadingNeg f c) (kneadingPos f c) := by
  refine Subset.antisymm hf.kneadingSpace_subset_omegaSpace fun ω hω ↦ ?_
  by_cases he0 : ω = eZero
  · subst he0; exact ⟨0, ⟨le_rfl, zero_le_one⟩, Or.inl hf.lowerItinerary_zero.symm⟩
  by_cases he1 : ω = eOne
  · subst he1; exact ⟨1, ⟨zero_le_one, le_rfl⟩, Or.inl hf.lowerItinerary_one.symm⟩
  have hω_gt : altLt eZero ω := altLt_iff_altLe_and_ne.mpr ⟨altLe_eZero ω, fun h ↦ he0 h.symm⟩
  have hω_lt : altLt ω eOne := altLt_iff_altLe_and_ne.mpr ⟨altLe_eOne ω, he1⟩
  let S : Set ℝ := {y ∈ Icc 0 1 \ precriticalSet f c | altLt (itinerary f c y) ω}
  have h0_mem : (0 : ℝ) ∈ S := by
    refine ⟨⟨⟨le_rfl, zero_le_one⟩, hf.zero_notMem_precriticalSet⟩, ?_⟩
    simpa [hf.itinerary_zero] using hω_gt
  have hS_bdd : BddAbove S := ⟨1, fun _ hy ↦ hy.1.1.2⟩
  let x : ℝ := sSup S
  have hx_mem : x ∈ Icc 0 1 :=
    ⟨le_csSup hS_bdd h0_mem, csSup_le ⟨0, h0_mem⟩ fun _ hy ↦ hy.1.1.2⟩
  have hlow_le : altLe (lowerItinerary f c x) ω := by
    rcases hx_mem.1.eq_or_lt with h0 | hx_pos
    · rw [← h0, hf.lowerItinerary_zero]; exact altLe_of_altLt hω_gt
    · by_contra hlt_n
      rw [not_altLe_iff_altLt] at hlt_n
      obtain ⟨k, hpref, hk⟩ := hlt_n
      have hlt_w : altLt ω (lowerItinerary f c x) := ⟨k, hpref, hk⟩
      have hne : ω k ≠ lowerItinerary f c x k := by
        rcases hk with ⟨_, hlt'⟩ | ⟨_, hlt'⟩ <;> [exact hlt'.ne; exact hlt'.ne']
      have hw_lt := altWordLt_prefixWord_of_lt hlt_w (Nat.lt_succ_self k) hne
      have htend := hf.tendsto_itinerary_nhdsLT ⟨hx_pos, hx_mem.2⟩
      have hpre : (fun u ↦ prefixWord u (k + 1)) ⁻¹' {prefixWord (lowerItinerary f c x) (k + 1)} ∈
          𝓝 (lowerItinerary f c x) :=
        ((isOpen_discrete _).preimage (continuous_prefixWord (k + 1))).mem_nhds rfl
      obtain ⟨u, hu, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hx_pos).mp (htend hpre)
      obtain ⟨z, hzS, huz⟩ := exists_lt_of_lt_csSup ⟨0, h0_mem⟩ (max_lt hu hx_pos)
      have hzx : z ≤ x := le_csSup hS_bdd hzS
      rcases hzx.eq_or_lt with rfl | hzx_lt
      · have hz_eq := hf.lowerItinerary_eq_itinerary hzS.1
        rw [hz_eq] at hlt_w
        exact altLt_irrefl _ (altLt_trans hlt_w hzS.2)
      · have hzu : z ∈ Ioo u x := ⟨(le_max_left _ _).trans_lt huz, hzx_lt⟩
        have hz_pref : prefixWord (itinerary f c z) (k + 1) =
            prefixWord (lowerItinerary f c x) (k + 1) := hsub hzu
        have hw_le := altWordLe_prefixWord_of_altLe (altLe_of_altLt hzS.2) (k + 1)
        rw [hz_pref] at hw_le
        exact altWordLt_irrefl _ (altWordLt_of_altWordLt_of_altWordLe hw_lt hw_le)
  have hle_upp : altLe ω (upperItinerary f c x) := by
    rcases hx_mem.2.eq_or_lt with h1 | hx_lt
    · rw [h1, hf.upperItinerary_one]; exact altLe_of_altLt hω_lt
    · by_contra hlt_n
      rw [not_altLe_iff_altLt] at hlt_n
      obtain ⟨k, hpref, hk⟩ := hlt_n
      have hlt_w : altLt (upperItinerary f c x) ω := ⟨k, hpref, hk⟩
      have hne : upperItinerary f c x k ≠ ω k := by
        rcases hk with ⟨_, hlt'⟩ | ⟨_, hlt'⟩ <;> [exact hlt'.ne; exact hlt'.ne']
      have hw_lt := altWordLt_prefixWord_of_lt hlt_w (Nat.lt_succ_self k) hne
      obtain ⟨y, hy, hy_pref⟩ :=
        hf.exists_mem_Ioo_sdiff_prefixWord_upper ⟨hx_mem.1, hx_lt⟩ (k + 1)
      have hy_not_S : y ∉ S := fun hyS ↦ (not_le_of_gt hy.1.1) (le_csSup hS_bdd hyS)
      have hy_ge : altLe ω (itinerary f c y) := by
        rw [← not_altLt_iff_altLe]
        intro hlt'
        exact hy_not_S ⟨⟨⟨hx_mem.1.trans hy.1.1.le, hy.1.2.le⟩, hy.2⟩, hlt'⟩
      have hw_le := altWordLe_prefixWord_of_altLe hy_ge (k + 1)
      rw [hy_pref] at hw_le
      exact altWordLt_irrefl _ (altWordLt_of_altWordLt_of_altWordLe hw_lt hw_le)
  rcases hlow_le with hlow_eq | hlow_lt
  · exact ⟨x, hx_mem, Or.inl hlow_eq.symm⟩
  rcases hle_upp with hupp_eq | hupp_lt
  · exact ⟨x, hx_mem, Or.inr hupp_eq⟩
  exfalso
  have hx_precrit : x ∈ precriticalSet f c := by
    by_contra hx_not
    have hlow_eq := hf.lowerItinerary_eq_itinerary ⟨hx_mem, hx_not⟩
    have hupp_eq := hf.upperItinerary_eq_itinerary ⟨hx_mem, hx_not⟩
    rw [hlow_eq] at hlow_lt; rw [hupp_eq] at hupp_lt
    exact altLt_irrefl ω (altLt_trans hupp_lt hlow_lt)
  obtain ⟨r, hr⟩ := mem_precriticalSet_iff.mp hx_precrit
  have hLU := hf.lower_upper_itinerary_of_mem_precriticalLevel r hr
  rcases Nat.even_or_odd r with heven | hodd
  · obtain ⟨hL, hU⟩ := hLU.1 heven
    rw [hL] at hlow_lt; rw [hU] at hupp_lt
    have hpref := prefixWord_eq_of_altLe_of_prefixWord_eq (altLe_of_altLt hlow_lt)
      (altLe_of_altLt hupp_lt) (by rw [prefixWord_prependWord, prefixWord_prependWord])
    rw [← prependWord_prefixWord_shift ω r, hpref, prefixWord_prependWord] at hlow_lt hupp_lt
    rw [altLt_prependWord_iff_of_even heven] at hlow_lt hupp_lt
    exact hω r ⟨hlow_lt, hupp_lt⟩
  · obtain ⟨hL, hU⟩ := hLU.2 hodd
    rw [hL] at hlow_lt; rw [hU] at hupp_lt
    have hpref := prefixWord_eq_of_altLe_of_prefixWord_eq (altLe_of_altLt hlow_lt)
      (altLe_of_altLt hupp_lt) (by rw [prefixWord_prependWord, prefixWord_prependWord])
    rw [← prependWord_prefixWord_shift ω r, hpref, prefixWord_prependWord] at hlow_lt hupp_lt
    rw [altLt_prependWord_iff_of_odd hodd] at hlow_lt hupp_lt
    exact hω r ⟨hupp_lt, hlow_lt⟩

end IsDecreasingLorenzMap

namespace IsExpansiveDecreasingLorenzMap

variable {f : ℝ → ℝ} {c : ℝ}

/-- Strict monotonicity of one-sided itineraries for expansive decreasing Lorenz maps:
if $x < y$ in $[0, 1]$, then $\tau_f(x+) \prec \tau_f(y-)$. -/
theorem altLt_upper_lower_of_lt (hf : IsExpansiveDecreasingLorenzMap f c) {x y : ℝ}
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (hxy : x < y) :
    altLt (upperItinerary f c x) (lowerItinerary f c y) := by
  refine altLt_iff_altLe_and_ne.mpr
    ⟨hf.isDecreasingLorenzMap.altLe_upper_lower_of_lt hx hy hxy, ?_⟩
  intro heq
  obtain ⟨z, hzIoo, hzC⟩ := hf.nonempty_Ioo_inter_precriticalSet hx.1 hxy hy.2
  have hz_mem : z ∈ Icc 0 1 := ⟨hx.1.trans hzIoo.1.le, hzIoo.2.le.trans hy.2⟩
  have h1 := hf.isDecreasingLorenzMap.altLe_upper_lower_of_lt hx hz_mem hzIoo.1
  have h2 := hf.isDecreasingLorenzMap.altLe_lower_upper hz_mem
  have h3 := hf.isDecreasingLorenzMap.altLe_upper_lower_of_lt hz_mem hy hzIoo.2
  rw [← heq] at h3
  have hzL_eq : lowerItinerary f c z = upperItinerary f c x :=
    altLe_antisymm (altLe_trans h2 h3) h1
  have hzU_eq : upperItinerary f c z = upperItinerary f c x :=
    altLe_antisymm h3 (altLe_trans h1 h2)
  have hneq : lowerItinerary f c z ≠ upperItinerary f c z := by
    obtain ⟨r, hr⟩ := mem_precriticalSet_iff.mp hzC
    have hLU := hf.isDecreasingLorenzMap.lower_upper_itinerary_of_mem_precriticalLevel r hr
    rcases Nat.even_or_odd r with heven | hodd
    · obtain ⟨hL, hU⟩ := hLU.1 heven
      intro h
      rw [hL, hU] at h
      have hs := congr_arg (shift r) h
      simp only [shift_prependWord] at hs
      have h0 := congr_fun hs 0
      rw [hf.isDecreasingLorenzMap.kneadingNeg_zero,
        hf.isDecreasingLorenzMap.kneadingPos_zero] at h0
      cases h0
    · obtain ⟨hL, hU⟩ := hLU.2 hodd
      intro h
      rw [hL, hU] at h
      have hs := congr_arg (shift r) h
      simp only [shift_prependWord] at hs
      have h0 := congr_fun hs 0
      rw [hf.isDecreasingLorenzMap.kneadingNeg_zero,
        hf.isDecreasingLorenzMap.kneadingPos_zero] at h0
      cases h0
  exact hneq (hzL_eq.trans hzU_eq.symm)

/-- Upward jump ordering: for any expansive decreasing Lorenz map,
$\sigma(k_-(f)) \prec \sigma(k_+(f))$. -/
theorem altLt_shift_kneading (hf : IsExpansiveDecreasingLorenzMap f c) :
    altLt (shift 1 (kneadingNeg f c)) (shift 1 (kneadingPos f c)) := by
  rw [← hf.isDecreasingLorenzMap.upperItinerary_limLeft_eq_shift_kneadingNeg,
    ← hf.isDecreasingLorenzMap.lowerItinerary_limRight_eq_shift_kneadingPos]
  exact hf.altLt_upper_lower_of_lt hf.isDecreasingLorenzMap.limLeft_mem_Icc
    hf.isDecreasingLorenzMap.limRight_mem_Icc hf.isDecreasingLorenzMap.limLeft_lt_limRight

private theorem kneading_even_odd_avoidance (hf : IsExpansiveDecreasingLorenzMap f c) :
    (∀ n : ℕ, Even n →
      shift n (kneadingNeg f c) ≠ kneadingPos f c ∧
      shift n (kneadingPos f c) ≠ kneadingNeg f c) ∧
    (∀ n : ℕ, Odd n →
      shift n (kneadingNeg f c) ≠ kneadingNeg f c ∧
      shift n (kneadingPos f c) ≠ kneadingPos f c) := by
  have hstep : ∀ n : ℕ,
      (Even n → ∃ x ∈ Icc 0 1, shift n (kneadingNeg f c) = lowerItinerary f c x) ∧
      (Odd n → ∃ x ∈ Icc 0 1, shift n (kneadingNeg f c) = upperItinerary f c x) ∧
      (Even n → ∃ y ∈ Icc 0 1, shift n (kneadingPos f c) = upperItinerary f c y) ∧
      (Odd n → ∃ y ∈ Icc 0 1, shift n (kneadingPos f c) = lowerItinerary f c y) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ ↦ ⟨c, hf.isDecreasingLorenzMap.c_mem_Icc, by simp [kneadingNeg_def]⟩,
        fun h ↦ (Nat.not_odd_zero h).elim,
        fun _ ↦ ⟨c, hf.isDecreasingLorenzMap.c_mem_Icc, by simp [kneadingPos_def]⟩,
        fun h ↦ (Nat.not_odd_zero h).elim⟩
    | succ n ih =>
      have hsuccL : ∀ {z : ℝ}, z ∈ Icc 0 1 →
          ∃ z' ∈ Icc 0 1, shift 1 (lowerItinerary f c z) = upperItinerary f c z' := by
        intro z hz
        rcases hz.1.eq_or_lt with rfl | hz0
        · rw [hf.isDecreasingLorenzMap.lowerItinerary_zero, shift_one_eZero]
          exact ⟨1, ⟨zero_le_one, le_rfl⟩, hf.isDecreasingLorenzMap.upperItinerary_one.symm⟩
        · rcases hz.2.eq_or_lt with rfl | hz1
          · rw [hf.isDecreasingLorenzMap.lowerItinerary_one, shift_one_eOne]
            exact ⟨0, ⟨le_rfl, zero_le_one⟩, hf.isDecreasingLorenzMap.upperItinerary_zero.symm⟩
          · by_cases hzc : z = c
            · subst hzc
              rw [← kneadingNeg_def,
                ← hf.isDecreasingLorenzMap.upperItinerary_limLeft_eq_shift_kneadingNeg]
              exact ⟨limLeft f z, hf.isDecreasingLorenzMap.limLeft_mem_Icc, rfl⟩
            · rw [← hf.isDecreasingLorenzMap.upperItinerary_apply_eq_shift_lower ⟨hz0, hz1⟩ hzc]
              exact ⟨f z, hf.isDecreasingLorenzMap.mapsTo hz, rfl⟩
      have hsuccU : ∀ {z : ℝ}, z ∈ Icc 0 1 →
          ∃ z' ∈ Icc 0 1, shift 1 (upperItinerary f c z) = lowerItinerary f c z' := by
        intro z hz
        rcases hz.1.eq_or_lt with rfl | hz0
        · rw [hf.isDecreasingLorenzMap.upperItinerary_zero, shift_one_eZero]
          exact ⟨1, ⟨zero_le_one, le_rfl⟩, hf.isDecreasingLorenzMap.lowerItinerary_one.symm⟩
        · rcases hz.2.eq_or_lt with rfl | hz1
          · rw [hf.isDecreasingLorenzMap.upperItinerary_one, shift_one_eOne]
            exact ⟨0, ⟨le_rfl, zero_le_one⟩, hf.isDecreasingLorenzMap.lowerItinerary_zero.symm⟩
          · by_cases hzc : z = c
            · subst hzc
              rw [← kneadingPos_def,
                ← hf.isDecreasingLorenzMap.lowerItinerary_limRight_eq_shift_kneadingPos]
              exact ⟨limRight f z, hf.isDecreasingLorenzMap.limRight_mem_Icc, rfl⟩
            · rw [← hf.isDecreasingLorenzMap.lowerItinerary_apply_eq_shift_upper ⟨hz0, hz1⟩ hzc]
              exact ⟨f z, hf.isDecreasingLorenzMap.mapsTo hz, rfl⟩
      refine ⟨fun he ↦ ?_, fun ho ↦ ?_, fun he ↦ ?_, fun ho ↦ ?_⟩
      · have ho' : Odd n := by rwa [Nat.even_add_one, Nat.not_even_iff_odd] at he
        obtain ⟨x, hx, hxn⟩ := ih.2.1 ho'
        obtain ⟨x', hx', hx'eq⟩ := hsuccU hx
        refine ⟨x', hx', ?_⟩
        rw [shift_add, hxn, hx'eq]
      · have he' : Even n := by rwa [Nat.odd_add_one, Nat.not_odd_iff_even] at ho
        obtain ⟨x, hx, hxn⟩ := ih.1 he'
        obtain ⟨x', hx', hx'eq⟩ := hsuccL hx
        refine ⟨x', hx', ?_⟩
        rw [shift_add, hxn, hx'eq]
      · have ho' : Odd n := by rwa [Nat.even_add_one, Nat.not_even_iff_odd] at he
        obtain ⟨y, hy, hyn⟩ := ih.2.2.2 ho'
        obtain ⟨y', hy', hy'eq⟩ := hsuccL hy
        refine ⟨y', hy', ?_⟩
        rw [shift_add, hyn, hy'eq]
      · have he' : Even n := by rwa [Nat.odd_add_one, Nat.not_odd_iff_even] at ho
        obtain ⟨y, hy, hyn⟩ := ih.2.2.1 he'
        obtain ⟨y', hy', hy'eq⟩ := hsuccU hy
        refine ⟨y', hy', ?_⟩
        rw [shift_add, hyn, hy'eq]
  have hnot_LU : ∀ {x : ℝ}, x ∈ Icc 0 1 → lowerItinerary f c x ≠ kneadingPos f c := by
    intro x hx heq
    rcases lt_trichotomy x c with hxc | rfl | hxc
    · have h1 := hf.isDecreasingLorenzMap.altLe_lower_upper hx
      have h2 := hf.altLt_upper_lower_of_lt hx hf.isDecreasingLorenzMap.c_mem_Icc hxc
      have h3 : altLt (kneadingNeg f c) (kneadingPos f c) :=
        altLt_of_head_one_two hf.isDecreasingLorenzMap.kneadingNeg_zero
          hf.isDecreasingLorenzMap.kneadingPos_zero
      rw [← kneadingNeg_def] at h2
      rw [heq] at h1
      exact altLt_irrefl _ (altLt_trans h3 (altLt_of_altLe_of_altLt h1 h2))
    · rw [← kneadingNeg_def] at heq
      have h0 := congr_fun heq 0
      rw [hf.isDecreasingLorenzMap.kneadingNeg_zero,
        hf.isDecreasingLorenzMap.kneadingPos_zero] at h0
      cases h0
    · have hlt := hf.altLt_upper_lower_of_lt hf.isDecreasingLorenzMap.c_mem_Icc hx hxc
      rw [← kneadingPos_def, heq] at hlt
      exact altLt_irrefl _ hlt
  have hnot_UL : ∀ {x : ℝ}, x ∈ Icc 0 1 → upperItinerary f c x ≠ kneadingNeg f c := by
    intro x hx heq
    rcases lt_trichotomy x c with hxc | rfl | hxc
    · have hlt := hf.altLt_upper_lower_of_lt hx hf.isDecreasingLorenzMap.c_mem_Icc hxc
      rw [← kneadingNeg_def, heq] at hlt
      exact altLt_irrefl _ hlt
    · rw [← kneadingPos_def] at heq
      have h0 := congr_fun heq 0
      rw [hf.isDecreasingLorenzMap.kneadingPos_zero,
        hf.isDecreasingLorenzMap.kneadingNeg_zero] at h0
      cases h0
    · have h1 := hf.altLt_upper_lower_of_lt hf.isDecreasingLorenzMap.c_mem_Icc hx hxc
      have h2 := hf.isDecreasingLorenzMap.altLe_lower_upper hx
      have h3 : altLt (kneadingNeg f c) (kneadingPos f c) :=
        altLt_of_head_one_two hf.isDecreasingLorenzMap.kneadingNeg_zero
          hf.isDecreasingLorenzMap.kneadingPos_zero
      rw [← kneadingPos_def] at h1
      rw [heq] at h2
      exact altLt_irrefl _ (altLt_trans (altLt_of_altLt_of_altLe h1 h2) h3)
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · obtain ⟨x, hx, hxn⟩ := (hstep n).1 hn
    obtain ⟨y, hy, hyn⟩ := (hstep n).2.2.1 hn
    exact ⟨hxn ▸ hnot_LU hx, hyn ▸ hnot_UL hy⟩
  · obtain ⟨x, hx, hxn⟩ := (hstep n).2.1 hn
    obtain ⟨y, hy, hyn⟩ := (hstep n).2.2.2 hn
    exact ⟨hxn ▸ hnot_UL hx, hyn ▸ hnot_LU hy⟩

/-- Necessity of decreasing-admissibility: the kneading pair
$(k_-(f), k_+(f))$ of any topologically expansive decreasing Lorenz map is decreasing-admissible. -/
theorem isDecreasingAdmissible (hf : IsExpansiveDecreasingLorenzMap f c) :
    IsDecreasingAdmissible (kneadingNeg f c) (kneadingPos f c) := by
  have hD := hf.isDecreasingLorenzMap
  have hW := hD.isWeakAdmissible
  have hA := hf.kneading_even_odd_avoidance
  refine ⟨hD.kneadingNeg_zero, hD.kneadingPos_zero, hf.altLt_shift_kneading, fun j ↦ ?_⟩
  have hev : Even (2 * j) := even_two_mul j
  have hodd : Odd (2 * j + 1) := ⟨j, rfl⟩
  have hne_ev := hA.1 (2 * j) hev
  have hne_od := hA.2 (2 * j + 1) hodd
  have hkn_mem := hW.1
  have hkp_mem := hW.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    rcases h2 with heq | hlt
    · exact hne_ev.1 heq
    · exact hkn_mem (2 * j) ⟨h1, hlt⟩
  · rintro ⟨h1, h2⟩
    rcases h1 with heq | hlt
    · exact hne_ev.2 heq.symm
    · exact hkp_mem (2 * j) ⟨hlt, h2⟩
  · rintro ⟨h1, h2⟩
    rcases h1 with heq | hlt
    · exact hne_od.1 heq.symm
    · exact hkn_mem (2 * j + 1) ⟨hlt, h2⟩
  · rintro ⟨h1, h2⟩
    rcases h2 with heq | hlt
    · exact hne_od.2 heq
    · exact hkp_mem (2 * j + 1) ⟨h1, hlt⟩

end IsExpansiveDecreasingLorenzMap

end Papers.arxiv_2610_03327

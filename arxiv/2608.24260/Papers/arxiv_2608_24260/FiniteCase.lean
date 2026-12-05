module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierluigi San Pietro, Stefano Crespi
   Reghizzi, Antonio Restivo, "Guillotine and Tiling Cofiniteness in Unary Picture Languages",
   arXiv:2608.24260, https://arxiv.org/abs/2608.24260, DOI:
   https://doi.org/10.4204/EPTCS.451.19. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2608_24260.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factors
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The Finite Case: Sufficiency, Roots-of-Unity Obstruction, and Unified Characterization

This module formalizes Section 3 (`main.tex:453-865`) of San Pietro, Crespi Reghizzi, and
Restivo, *Guillotine and Tiling Cofiniteness in Unary Picture Languages* (`arXiv:2608.24260`).

## Main results

* `exists_guillotineWidth_not_dvd`: Lemma 2 (`lem:Wh-cofinite`, `main.tex:484-488`), the
  prime-avoiding LCM stacking construction.
* `guillotineWidths_cofinite`: Corollary 3 (`cor:Wh-cofinite`, `main.tex:511-517`).
* `guillotineClosure_asymptoticallyCofinite_of_gcd`: Theorem 4 (`thm:guillotine-suff`,
  `main.tex:594-597`), sufficiency for finite tile sets.
* `tiling_width_dvd_of_tileHeightsAvoid_empty`, `tiling_root_obstruction`, and
  `root_obstruction_lemma`: Lemma 5 (`lem:root-obstruction`, `main.tex:632-647`), the
  roots-of-unity tiling obstruction for arbitrary tile sets.
* `necessity_of_asymptoticallyCofinite`: Theorem 6 (`thm:necessity`, `main.tex:775-783`),
  simultaneous necessity for both `F^{⊖⦶+}` and `F^{++}`.
* `guillotine_divisibility_obstruction`: Remark 1 (`main.tex:809-826`), tree-induction
  obstruction for guillotine decompositions alone.
* `unified_characterization_finite`: Corollary 7 (`cor:unified`, `main.tex:835-844`), the
  three-way equivalence for finite tile sets, together with the symmetry and eventual-equality
  remarks (`main.tex:853-864`).
-/

public section

namespace Papers.arxiv_2608_24260

/-! ### Section 3.1: Sufficiency for the guillotine closure -/

/-- Lemma 2 (`lem:Wh-cofinite`, `main.tex:484-488`, Prime-avoiding LCM construction): for every
prime `r` and every `h ∈ ⟨H_r⟩`, there exists `w ∈ W_h` with `r ∤ w`. -/
theorem exists_guillotineWidth_not_dvd {F : Set (ℕ+ × ℕ+)} {r : ℕ} (hr : Nat.Prime r)
    {h : ℕ+} (hh : h ∈ AddSubsemigroup.closure (tileHeightsAvoid F r)) :
    ∃ w ∈ guillotineWidths F h, ¬ r ∣ (w : ℕ) := by
  induction hh using AddSubsemigroup.closure_induction with
  | mem x hx =>
    rcases (mem_tileHeightsAvoid.mp hx) with ⟨w, hwF, hrw⟩
    exact ⟨w, mem_guillotineWidths.mpr (subset_guillotineClosure F hwF), hrw⟩
  | add x y _ _ ihx ihy =>
    rcases ihx with ⟨w₁, hw₁, hrw₁⟩
    rcases ihy with ⟨w₂, hw₂, hrw₂⟩
    let l : ℕ+ := ⟨Nat.lcm (w₁ : ℕ) (w₂ : ℕ), Nat.lcm_pos w₁.pos w₂.pos⟩
    have hrl : ¬ r ∣ (l : ℕ) := by
      intro hdvd
      have hmul : r ∣ (w₁ : ℕ) * (w₂ : ℕ) := dvd_trans hdvd (Nat.lcm_dvd_mul _ _)
      rcases hr.dvd_mul.mp hmul with h₁ | h₂
      · exact hrw₁ h₁
      · exact hrw₂ h₂
    rcases Nat.dvd_lcm_left (w₁ : ℕ) (w₂ : ℕ) with ⟨q₁, hq₁⟩
    rcases Nat.dvd_lcm_right (w₁ : ℕ) (w₂ : ℕ) with ⟨q₂, hq₂⟩
    have hq₁_pos : 0 < q₁ := by
      by_contra h0
      have hq0 : q₁ = 0 := by omega
      rw [hq0, mul_zero] at hq₁
      exact l.ne_zero hq₁
    have hq₂_pos : 0 < q₂ := by
      by_contra h0
      have hq0 : q₂ = 0 := by omega
      rw [hq0, mul_zero] at hq₂
      exact l.ne_zero hq₂
    let q₁' : ℕ+ := ⟨q₁, hq₁_pos⟩
    let q₂' : ℕ+ := ⟨q₂, hq₂_pos⟩
    have hl₁ : l = q₁' * w₁ := PNat.coe_inj.mp <| by
      rw [PNat.mul_coe]
      exact hq₁.trans (mul_comm _ _)
    have hl₂ : l = q₂' * w₂ := PNat.coe_inj.mp <| by
      rw [PNat.mul_coe]
      exact hq₂.trans (mul_comm _ _)
    have hx_l : (x, l) ∈ guillotineClosure F := by
      rw [hl₁]
      exact guillotineClosure_mul_width q₁' (mem_guillotineWidths.mp hw₁)
    have hy_l : (y, l) ∈ guillotineClosure F := by
      rw [hl₂]
      exact guillotineClosure_mul_width q₂' (mem_guillotineWidths.mp hw₂)
    exact ⟨l, mem_guillotineWidths.mpr (guillotineClosure_vert hx_l hy_l), hrl⟩

/-- Corollary 3 (`cor:Wh-cofinite`, `main.tex:511-517`): if `h ∈ ⟨H⟩ ∩ ⋂_{p ∈ P} ⟨H_p⟩`, then
`W_h` is cofinite in `ℕ+`. -/
theorem guillotineWidths_cofinite {F : Set (ℕ+ × ℕ+)} {h : ℕ+}
    (hH : h ∈ AddSubsemigroup.closure (tileHeights F))
    (hHp : ∀ p ∈ tileWidthPrimes F, h ∈ AddSubsemigroup.closure (tileHeightsAvoid F p)) :
    (guillotineWidths F h)ᶜ.Finite := by
  rw [← coe_guillotineWidthsSubsemigroup F h, addSubsemigroup_cofinite_iff_gcd_eq_one,
    coe_guillotineWidthsSubsemigroup]
  have havoid : ∀ r : ℕ, Nat.Prime r → ∃ w ∈ guillotineWidths F h, ¬ r ∣ (w : ℕ) := by
    intro r hr
    by_cases hrP : r ∈ tileWidthPrimes F
    · exact exists_guillotineWidth_not_dvd hr (hHp r hrP)
    · have hEq : tileHeightsAvoid F r = tileHeights F :=
        tileHeightsAvoid_eq_tileHeights_of_notMem hr hrP
      exact exists_guillotineWidth_not_dvd hr (hEq ▸ hH)
  rcases havoid 2 Nat.prime_two with ⟨w₂, hw₂, _⟩
  have hpos : 0 < pnatSetGcd (guillotineWidths F h) :=
    pnatSetGcd_pos_of_nonempty ⟨w₂, hw₂⟩
  by_contra hne
  rcases Nat.exists_prime_and_dvd hne with ⟨r, hr, hrdvd⟩
  rcases havoid r hr with ⟨w, hw, hrw⟩
  exact hrw (dvd_trans hrdvd (pnatSetGcd_dvd_of_mem hw))

/-- For any finite tile set `F`, the set `P` of primes dividing some tile width is finite
(`main.tex:601`). -/
theorem finite_tileWidthPrimes {F : Set (ℕ+ × ℕ+)} (hfin : F.Finite) :
    (tileWidthPrimes F).Finite := by
  have hsub : tileWidthPrimes F ⊆ ⋃ t ∈ F, ((t.2 : ℕ).primeFactors : Set ℕ) := by
    intro p hp
    rcases (mem_tileWidthPrimes.mp hp) with ⟨hprime, h, w, hmem, hdvd⟩
    refine Set.mem_biUnion hmem ?_
    exact Finset.mem_coe.mpr (Nat.mem_primeFactors.mpr ⟨hprime, hdvd, w.ne_zero⟩)
  exact (hfin.biUnion fun _ _ ↦ Finset.finite_toSet _).subset hsub

/-- Theorem 4 (`thm:guillotine-suff`, `main.tex:594-597`, Sufficiency for the guillotine
closure): for a finite tile set `F`, if `gcd(H) = 1` and `gcd(H_p) = 1` for every `p ∈ P`, then
`F^{⊖⦶+}` is asymptotically cofinite. -/
theorem guillotineClosure_asymptoticallyCofinite_of_gcd {F : Set (ℕ+ × ℕ+)} (hfin : F.Finite)
    (hH : pnatSetGcd (tileHeights F) = 1)
    (hP : ∀ p ∈ tileWidthPrimes F, pnatSetGcd (tileHeightsAvoid F p) = 1) :
    IsAsymptoticallyCofinite (guillotineClosure F) := by
  have hH_cof : (AddSubsemigroup.closure (tileHeights F) : Set ℕ+)ᶜ.Finite :=
    (closure_cofinite_iff_gcd_eq_one _).mpr hH
  have hP_cof : ∀ p ∈ tileWidthPrimes F,
      (AddSubsemigroup.closure (tileHeightsAvoid F p) : Set ℕ+)ᶜ.Finite :=
    fun p hp ↦ (closure_cofinite_iff_gcd_eq_one _).mpr (hP p hp)
  let I : Set ℕ+ :=
    (AddSubsemigroup.closure (tileHeights F) : Set ℕ+) ∩
      ⋂ p ∈ tileWidthPrimes F, (AddSubsemigroup.closure (tileHeightsAvoid F p) : Set ℕ+)
  have hI_cof : Iᶜ.Finite := by
    have hcompl :
        Iᶜ = (AddSubsemigroup.closure (tileHeights F) : Set ℕ+)ᶜ ∪
          ⋃ p ∈ tileWidthPrimes F,
            (AddSubsemigroup.closure (tileHeightsAvoid F p) : Set ℕ+)ᶜ := by
      simp only [I, Set.compl_inter, Set.compl_iInter]
    rw [hcompl]
    exact hH_cof.union ((finite_tileWidthPrimes hfin).biUnion hP_cof)
  rcases cofinite_pnat_iff_exists_bound.mp hI_cof with ⟨N, hN⟩
  have hN_mem : N ∈ I := hN N le_rfl
  have hN1_mem : N + 1 ∈ I := hN (N + 1) (PNat.lt_add_right N 1).le
  have hW₁ : (guillotineWidths F N)ᶜ.Finite :=
    guillotineWidths_cofinite hN_mem.1 (fun p hp ↦ Set.mem_iInter₂.mp hN_mem.2 p hp)
  have hW₂ : (guillotineWidths F (N + 1))ᶜ.Finite :=
    guillotineWidths_cofinite hN1_mem.1 (fun p hp ↦ Set.mem_iInter₂.mp hN1_mem.2 p hp)
  rcases cofinite_pnat_iff_exists_bound.mp hW₁ with ⟨w₁, hw₁⟩
  rcases cofinite_pnat_iff_exists_bound.mp hW₂ with ⟨w₂, hw₂⟩
  let w₀ : ℕ+ := max w₁ w₂
  have hpair_gcd : pnatSetGcd ({N, N + 1} : Set ℕ+) = 1 := by
    rw [pnatSetGcd_pair, PNat.add_coe, PNat.one_coe]
    exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (N : ℕ))).gcd_eq_one
  have hpair_cof : (AddSubsemigroup.closure ({N, N + 1} : Set ℕ+) : Set ℕ+)ᶜ.Finite :=
    (closure_cofinite_iff_gcd_eq_one _).mpr hpair_gcd
  rcases cofinite_pnat_iff_exists_bound.mp hpair_cof with ⟨h₀, hh₀⟩
  rw [isAsymptoticallyCofinite_iff]
  refine ⟨h₀, w₀, fun h w hh hw ↦ ?_⟩
  let V : AddSubsemigroup ℕ+ :=
    { carrier := { k | (k, w) ∈ guillotineClosure F }
      add_mem' := fun hk₁ hk₂ ↦ guillotineClosure_vert hk₁ hk₂ }
  have hsubV : ({N, N + 1} : Set ℕ+) ⊆ (V : Set ℕ+) := by
    intro k hk
    rcases hk with rfl | rfl
    · exact mem_guillotineWidths.mp (hw₁ w (le_trans (le_max_left w₁ w₂) hw))
    · exact mem_guillotineWidths.mp (hw₂ w (le_trans (le_max_right w₁ w₂) hw))
  exact (AddSubsemigroup.closure_le.mpr hsubV) (hh₀ h hh)

/-! ### Section 3.2: Roots-of-unity obstruction and necessity -/

/-- If every tile in `F` has width divisible by `d`, then every tiled rectangle `(h, w) ∈ F^{++}`
has width divisible by `d` (`main.tex:649-652`). -/
theorem tiling_width_dvd_of_forall_dvd {F : Set (ℕ+ × ℕ+)} {d : ℕ}
    (hall : ∀ h w : ℕ+, (h, w) ∈ F → d ∣ (w : ℕ)) {h w : ℕ+}
    (hm : (h, w) ∈ tilingClosure F) : d ∣ (w : ℕ) := by
  rcases mem_tilingClosure_iff.mp hm with ⟨T⟩
  rw [T.width_eq_sum_row_zero]
  refine Finset.dvd_sum fun t ht ↦ ?_
  split_ifs
  · exact hall t.height t.width (T.size_mem t ht)
  · exact dvd_zero d

/-- If every tile in `F` has height divisible by `d`, then every tiled rectangle
`(h, w) ∈ F^{++}` has height divisible by `d` (`main.tex:787-789,992-993`). -/
theorem tiling_height_dvd_of_forall_dvd {F : Set (ℕ+ × ℕ+)} {d : ℕ}
    (hall : ∀ h w : ℕ+, (h, w) ∈ F → d ∣ (h : ℕ)) {h w : ℕ+}
    (hm : (h, w) ∈ tilingClosure F) : d ∣ (h : ℕ) := by
  rcases mem_tilingClosure_iff.mp hm with ⟨T⟩
  rw [T.height_eq_sum_col_zero]
  refine Finset.dvd_sum fun t ht ↦ ?_
  split_ifs
  · exact hall t.height t.width (T.size_mem t ht)
  · exact dvd_zero d

private lemma geom_sum_primitiveRoot_eq_zero_iff {z : ℂ} {k : ℕ}
    (hz : IsPrimitiveRoot z k) (hk : 1 < k) (m : ℕ) :
    (∑ s ∈ Finset.range m, z ^ s) = 0 ↔ k ∣ m := by
  have hz_ne_one : z ≠ 1 := hz.ne_one (by omega)
  have hsub_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz_ne_one
  have hmul : (∑ s ∈ Finset.range m, z ^ s) * (z - 1) = z ^ m - 1 := geom_sum_mul z m
  constructor
  · intro hsum
    rw [hsum, zero_mul] at hmul
    exact hz.pow_eq_one_iff_dvd m |>.mp (sub_eq_zero.mp hmul.symm)
  · intro hdvd
    have hpow : z ^ m = 1 := (hz.pow_eq_one_iff_dvd m).mpr hdvd
    rw [hpow, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right hsub_ne

private lemma sum_Ico_pow_eq_mul_geom_sum (z : ℂ) (a m : ℕ) :
    ∑ s ∈ Finset.Ico a (a + m), z ^ s = z ^ a * ∑ s ∈ Finset.range m, z ^ s := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ pow_add z a s

/-- First clause of Lemma 5 (`lem:root-obstruction`, `main.tex:638-639`): if `H_d = ∅`, then
every `(h, w) ∈ F^{++}` satisfies `d ∣ w`. -/
theorem tiling_width_dvd_of_tileHeightsAvoid_empty {F : Set (ℕ+ × ℕ+)} {d : ℕ}
    (hemp : tileHeightsAvoid F d = ∅) {h w : ℕ+} (hm : (h, w) ∈ tilingClosure F) :
    d ∣ (w : ℕ) := by
  refine tiling_width_dvd_of_forall_dvd (fun ht wt hmem ↦ ?_) hm
  by_contra hndvd
  have hIn : ht ∈ tileHeightsAvoid F d := mem_tileHeightsAvoid.mpr ⟨wt, hmem, hndvd⟩
  rw [hemp] at hIn
  exact hIn

/-- Second clause of Lemma 5 (`lem:root-obstruction`, `main.tex:641-646`): if `d ≥ 2` and
`H_d ≠ ∅`, then every `(h, w) ∈ F^{++}` satisfies `d ∣ w ∨ gcd(H_d) ∣ h`. -/
theorem tiling_root_obstruction {F : Set (ℕ+ × ℕ+)} {d : ℕ} (hd : 2 ≤ d)
    (hne : (tileHeightsAvoid F d).Nonempty) {h w : ℕ+} (hm : (h, w) ∈ tilingClosure F) :
    d ∣ (w : ℕ) ∨ pnatSetGcd (tileHeightsAvoid F d) ∣ (h : ℕ) := by
  set g := pnatSetGcd (tileHeightsAvoid F d)
  have hg_pos : 0 < g := pnatSetGcd_pos_of_nonempty hne
  by_cases hg1 : g = 1
  · right
    rw [hg1]
    exact one_dvd (h : ℕ)
  have hg_gt : 1 < g := by omega
  rcases mem_tilingClosure_iff.mp hm with ⟨T⟩
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / g)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
  have hω : IsPrimitiveRoot ω g := Complex.isPrimitiveRoot_exp g (by omega)
  have hζ : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d (by omega)
  have htile_zero : ∀ t ∈ T.tiles, ∑ p ∈ t.cells, ω ^ p.1 * ζ ^ p.2 = 0 := by
    intro t ht
    rw [t.sum_cells (fun r c ↦ ω ^ r * ζ ^ c)]
    have hsplit :
        (∑ r ∈ Finset.Ico t.rowStart (t.rowStart + t.height),
            ∑ c ∈ Finset.Ico t.colStart (t.colStart + t.width), ω ^ r * ζ ^ c) =
          (∑ r ∈ Finset.Ico t.rowStart (t.rowStart + t.height), ω ^ r) *
            (∑ c ∈ Finset.Ico t.colStart (t.colStart + t.width), ζ ^ c) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hsplit, sum_Ico_pow_eq_mul_geom_sum, sum_Ico_pow_eq_mul_geom_sum]
    by_cases hdw : d ∣ (t.width : ℕ)
    · have hcz : (∑ s ∈ Finset.range (t.width : ℕ), ζ ^ s) = 0 :=
        (geom_sum_primitiveRoot_eq_zero_iff hζ (by omega) (t.width : ℕ)).mpr hdw
      rw [hcz, mul_zero, mul_zero]
    · have ht_mem : t.height ∈ tileHeightsAvoid F d :=
        mem_tileHeightsAvoid.mpr ⟨t.width, T.size_mem t ht, hdw⟩
      have hgh : g ∣ (t.height : ℕ) := pnatSetGcd_dvd_of_mem ht_mem
      have hrz : (∑ s ∈ Finset.range (t.height : ℕ), ω ^ s) = 0 :=
        (geom_sum_primitiveRoot_eq_zero_iff hω hg_gt (t.height : ℕ)).mpr hgh
      rw [hrz, mul_zero, zero_mul]
  have hrect_zero : ∑ p ∈ rectCells h w, ω ^ p.1 * ζ ^ p.2 = 0 := by
    rw [T.sum_cells_eq]
    exact Finset.sum_eq_zero htile_zero
  rw [sum_rectCells (f := fun r c ↦ ω ^ r * ζ ^ c)] at hrect_zero
  have hrect_split :
      (∑ r ∈ Finset.Ico 0 (h : ℕ), ∑ c ∈ Finset.Ico 0 (w : ℕ), ω ^ r * ζ ^ c) =
        (∑ r ∈ Finset.range (h : ℕ), ω ^ r) * (∑ c ∈ Finset.range (w : ℕ), ζ ^ c) := by
    simp only [Nat.Ico_zero_eq_range]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hrect_split] at hrect_zero
  rcases mul_eq_zero.mp hrect_zero with hrow | hcol
  · right
    exact (geom_sum_primitiveRoot_eq_zero_iff hω hg_gt (h : ℕ)).mp hrow
  · left
    exact (geom_sum_primitiveRoot_eq_zero_iff hζ (by omega) (w : ℕ)).mp hcol

/-- Lemma 5 (`lem:root-obstruction`, `main.tex:632-647`, Roots-of-unity obstruction):
combined 1-to-1 statement for an arbitrary tile set `F` and divisor `d ≥ 2`. -/
theorem root_obstruction_lemma {F : Set (ℕ+ × ℕ+)} {d : ℕ} (hd : 2 ≤ d) :
    (tileHeightsAvoid F d = ∅ → ∀ h w : ℕ+, (h, w) ∈ tilingClosure F → d ∣ (w : ℕ)) ∧
    ((tileHeightsAvoid F d).Nonempty →
      ∀ h w : ℕ+, (h, w) ∈ tilingClosure F →
        d ∣ (w : ℕ) ∨ pnatSetGcd (tileHeightsAvoid F d) ∣ (h : ℕ)) :=
  ⟨fun hemp _ _ hm ↦ tiling_width_dvd_of_tileHeightsAvoid_empty hemp hm,
   fun hne _ _ hm ↦ tiling_root_obstruction hd hne hm⟩

/-- Necessity for the tiling closure (core of Theorem 6 and Theorem 9): if `F^{++}` is
asymptotically cofinite, then `gcd(H) = 1` and `gcd(H_p) = 1` for every `p ∈ P`. -/
theorem gcd_conditions_of_tilingClosure_asymptoticallyCofinite {F : Set (ℕ+ × ℕ+)}
    (hcof : IsAsymptoticallyCofinite (tilingClosure F)) :
    pnatSetGcd (tileHeights F) = 1 ∧
      ∀ p ∈ tileWidthPrimes F, pnatSetGcd (tileHeightsAvoid F p) = 1 := by
  rcases isAsymptoticallyCofinite_iff.mp hcof with ⟨h₀, w₀, hrect⟩
  have hFne : F.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hm := hrect h₀ w₀ le_rfl le_rfl
    rw [hemp, tilingClosure_empty] at hm
    exact hm
  have hHne : (tileHeights F).Nonempty := by
    rcases hFne with ⟨⟨h, w⟩, hmem⟩
    exact ⟨h, mem_tileHeights.mpr ⟨w, hmem⟩⟩
  have hH_gcd : pnatSetGcd (tileHeights F) = 1 := by
    set g := pnatSetGcd (tileHeights F)
    have hg_pos : 0 < g := pnatSetGcd_pos_of_nonempty hHne
    by_contra hne1
    have hg_gt : 1 < g := by omega
    have hall : ∀ h w : ℕ+, (h, w) ∈ F → g ∣ (h : ℕ) :=
      fun h w hmem ↦ pnatSetGcd_dvd_of_mem (mem_tileHeights.mpr ⟨w, hmem⟩)
    let h_bad : ℕ+ := ⟨g * (h₀ : ℕ) + 1, Nat.succ_pos _⟩
    have hge : h₀ ≤ h_bad := by
      change (h₀ : ℕ) ≤ g * (h₀ : ℕ) + 1
      have : 1 * (h₀ : ℕ) ≤ g * (h₀ : ℕ) := Nat.mul_le_mul_right _ hg_pos
      omega
    have hdvd : g ∣ (h_bad : ℕ) := tiling_height_dvd_of_forall_dvd hall (hrect h_bad w₀ hge le_rfl)
    have h1 : g ∣ 1 := (Nat.dvd_add_right (dvd_mul_right g (h₀ : ℕ))).mp hdvd
    exact hne1 (Nat.dvd_one.mp h1)
  refine ⟨hH_gcd, fun p hp ↦ ?_⟩
  have hp_prime : Nat.Prime p := (mem_tileWidthPrimes.mp hp).1
  have hp_ge2 : 2 ≤ p := hp_prime.two_le
  by_cases hemp : tileHeightsAvoid F p = ∅
  · exfalso
    let w_bad : ℕ+ := ⟨p * (w₀ : ℕ) + 1, Nat.succ_pos _⟩
    have hwge : w₀ ≤ w_bad := by
      change (w₀ : ℕ) ≤ p * (w₀ : ℕ) + 1
      have : 1 * (w₀ : ℕ) ≤ p * (w₀ : ℕ) := Nat.mul_le_mul_right _ (by omega)
      omega
    have hdvd : p ∣ (w_bad : ℕ) :=
      tiling_width_dvd_of_tileHeightsAvoid_empty hemp (hrect h₀ w_bad le_rfl hwge)
    have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_right p (w₀ : ℕ))).mp hdvd
    exact hp_prime.ne_one (Nat.dvd_one.mp h1)
  · have hne_avoid : (tileHeightsAvoid F p).Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
    set g := pnatSetGcd (tileHeightsAvoid F p)
    have hg_pos : 0 < g := pnatSetGcd_pos_of_nonempty hne_avoid
    by_contra hne1
    let h_bad : ℕ+ := ⟨g * (h₀ : ℕ) + 1, Nat.succ_pos _⟩
    let w_bad : ℕ+ := ⟨p * (w₀ : ℕ) + 1, Nat.succ_pos _⟩
    have hhge : h₀ ≤ h_bad := by
      change (h₀ : ℕ) ≤ g * (h₀ : ℕ) + 1
      have : 1 * (h₀ : ℕ) ≤ g * (h₀ : ℕ) := Nat.mul_le_mul_right _ hg_pos
      omega
    have hwge : w₀ ≤ w_bad := by
      change (w₀ : ℕ) ≤ p * (w₀ : ℕ) + 1
      have : 1 * (w₀ : ℕ) ≤ p * (w₀ : ℕ) := Nat.mul_le_mul_right _ (by omega)
      omega
    rcases tiling_root_obstruction hp_ge2 hne_avoid (hrect h_bad w_bad hhge hwge) with hpw | hgh
    · have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_right p (w₀ : ℕ))).mp hpw
      exact hp_prime.ne_one (Nat.dvd_one.mp h1)
    · have h1 : g ∣ 1 := (Nat.dvd_add_right (dvd_mul_right g (h₀ : ℕ))).mp hgh
      exact hne1 (Nat.dvd_one.mp h1)

/-- Theorem 6 (`thm:necessity`, `main.tex:775-783`, Necessity): for `S ∈ {F^{⊖⦶+}, F^{++}}`,
if `S` is asymptotically cofinite then `gcd(H) = 1` and `gcd(H_p) = 1` for every `p ∈ P`. -/
theorem necessity_of_asymptoticallyCofinite {F S : Set (ℕ+ × ℕ+)}
    (hS : S = guillotineClosure F ∨ S = tilingClosure F)
    (hcof : IsAsymptoticallyCofinite S) :
    pnatSetGcd (tileHeights F) = 1 ∧
      ∀ p ∈ tileWidthPrimes F, pnatSetGcd (tileHeightsAvoid F p) = 1 := by
  rcases hS with rfl | rfl
  · exact gcd_conditions_of_tilingClosure_asymptoticallyCofinite
      (hcof.mono (guillotineClosure_subset_tilingClosure F))
  · exact gcd_conditions_of_tilingClosure_asymptoticallyCofinite hcof

/-- Remark 1 (`main.tex:809-826`): for the guillotine closure alone, the divisibility obstruction
`d ∣ w ∨ g ∣ h` follows by direct structural induction on the guillotine decomposition tree. -/
theorem guillotine_divisibility_obstruction {F : Set (ℕ+ × ℕ+)} {d g : ℕ}
    (hbase : ∀ h w : ℕ+, (h, w) ∈ F → d ∣ (w : ℕ) ∨ g ∣ (h : ℕ))
    {h w : ℕ+} (hm : (h, w) ∈ guillotineClosure F) :
    d ∣ (w : ℕ) ∨ g ∣ (h : ℕ) := by
  have hgen : ∀ p : ℕ+ × ℕ+, GuillotineMem F p → d ∣ (p.2 : ℕ) ∨ g ∣ (p.1 : ℕ) := by
    intro p hp
    induction hp with
    | base hmem => exact hbase _ _ hmem
    | horiz _ _ ih₁ ih₂ =>
      rcases ih₁ with hw₁ | hh
      · rcases ih₂ with hw₂ | hh
        · left
          rw [PNat.add_coe]
          exact dvd_add hw₁ hw₂
        · exact Or.inr hh
      · exact Or.inr hh
    | vert _ _ ih₁ ih₂ =>
      rcases ih₁ with hw | hh₁
      · exact Or.inl hw
      · rcases ih₂ with hw | hh₂
        · exact Or.inl hw
        · right
          rw [PNat.add_coe]
          exact dvd_add hh₁ hh₂
  exact hgen (h, w) (mem_guillotineClosure_iff.mp hm)

/-! ### Section 3.3: Unified characterization for finite tile sets -/

/-- Corollary 7 (`cor:unified`, `main.tex:835-844`, Unified characterization): for a finite tile
set `F ⊆ ℕ+ × ℕ+`, asymptotic cofiniteness of `F^{⊖⦶+}`, asymptotic cofiniteness of `F^{++}`,
and the gcd condition `gcd(H) = 1 ∧ ∀ p ∈ P, gcd(H_p) = 1` are equivalent. -/
theorem unified_characterization_finite {F : Set (ℕ+ × ℕ+)} (hfin : F.Finite) :
    List.TFAE
      [ IsAsymptoticallyCofinite (guillotineClosure F),
        IsAsymptoticallyCofinite (tilingClosure F),
        pnatSetGcd (tileHeights F) = 1 ∧
          ∀ p ∈ tileWidthPrimes F, pnatSetGcd (tileHeightsAvoid F p) = 1 ] := by
  tfae_have 1 → 2 := fun h ↦ h.mono (guillotineClosure_subset_tilingClosure F)
  tfae_have 2 → 3 := gcd_conditions_of_tilingClosure_asymptoticallyCofinite
  tfae_have 3 → 1 := fun ⟨hH, hP⟩ ↦
    guillotineClosure_asymptoticallyCofinite_of_gcd hfin hH hP
  tfae_finish

/-- Symmetry remark after Corollary 7 (`main.tex:853-857`): for a finite tile set `F`, the gcd
condition is equivalent to its transpose obtained by exchanging height and width. -/
theorem gcd_conditions_transpose_iff_finite {F : Set (ℕ+ × ℕ+)} (hfin : F.Finite) :
    (pnatSetGcd (tileHeights F) = 1 ∧
        ∀ p ∈ tileWidthPrimes F, pnatSetGcd (tileHeightsAvoid F p) = 1) ↔
      (pnatSetGcd (tileHeights (Prod.swap '' F)) = 1 ∧
        ∀ p ∈ tileWidthPrimes (Prod.swap '' F),
          pnatSetGcd (tileHeightsAvoid (Prod.swap '' F) p) = 1) := by
  have hfin' : (Prod.swap '' F).Finite := hfin.image Prod.swap
  have h₁ : IsAsymptoticallyCofinite (tilingClosure F) ↔
      (pnatSetGcd (tileHeights F) = 1 ∧
        ∀ p ∈ tileWidthPrimes F, pnatSetGcd (tileHeightsAvoid F p) = 1) :=
    (unified_characterization_finite hfin).out 2 3
  have h₂ : IsAsymptoticallyCofinite (tilingClosure (Prod.swap '' F)) ↔
      (pnatSetGcd (tileHeights (Prod.swap '' F)) = 1 ∧
        ∀ p ∈ tileWidthPrimes (Prod.swap '' F),
          pnatSetGcd (tileHeightsAvoid (Prod.swap '' F) p) = 1) :=
    (unified_characterization_finite hfin').out 2 3
  rw [← h₁, ← h₂, isAsymptoticallyCofinite_iff, isAsymptoticallyCofinite_iff]
  constructor
  · rintro ⟨h₀, w₀, hrect⟩
    refine ⟨w₀, h₀, fun h w hh hw ↦ ?_⟩
    exact mem_tilingClosure_swap_iff.mpr (hrect w h hw hh)
  · rintro ⟨h₀, w₀, hrect⟩
    refine ⟨w₀, h₀, fun h w hh hw ↦ ?_⟩
    exact mem_tilingClosure_swap_iff.mp (hrect w h hw hh)

/-- Eventual-equality remark after Corollary 7 (`main.tex:859-864`): whenever `F^{⊖⦶+}` is
asymptotically cofinite, `F^{⊖⦶+}` and `F^{++}` coincide on all sufficiently large rectangles. -/
theorem guillotineClosure_eq_tilingClosure_eventually {F : Set (ℕ+ × ℕ+)}
    (hcof : IsAsymptoticallyCofinite (guillotineClosure F)) :
    ∃ h₀ w₀ : ℕ+, ∀ h w : ℕ+, h₀ ≤ h → w₀ ≤ w →
      ((h, w) ∈ guillotineClosure F ↔ (h, w) ∈ tilingClosure F) := by
  rcases isAsymptoticallyCofinite_iff.mp hcof with ⟨h₀, w₀, hrect⟩
  refine ⟨h₀, w₀, fun h w hh hw ↦ ?_⟩
  have hmem : (h, w) ∈ guillotineClosure F := hrect h w hh hw
  exact ⟨fun _ ↦ guillotineClosure_subset_tilingClosure F hmem, fun _ ↦ hmem⟩

end Papers.arxiv_2608_24260

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, "Structural Analysis of
   Directional qLDPC Codes", arXiv:2602.19057 (v1), https://arxiv.org/abs/2602.19057. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2602_19057.CaseStudyDeps

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Commensurate `12m × 6m` Case-Study Family: `2m`-Weight Motif and Distance Bounds

Formalizes the two-orbit `2m`-weight commuting motif and upper/lower minimum-distance bounds for
the `12m × 6m` case-study family, under standard Lean axioms, following Rowshan
(`arXiv:2602.19057v1`, Sections X.D and XI, Table II, and Appendix P):

1. **Weight-`2m` commuting motif (`motifPoint`, `motifSupport`, `card_motifSupport`, `motifVec`,
   `hammingNorm_motifVec`, `motifVec_mem_zCode_of_even_fst`, `motifVec_mem_xCode_of_odd_fst`)**:
   two-orbit motif `S(p)` along `r = (4, 2)` and `t = (12, 6)` of exact Hamming weight `2m`
   commuting with all opposite-type stabilizers.
2. **Nontrivial logical classes and distance bounds (`caseStudyData0`, `caseStudyData1`,
   `motifVec_caseStudyData0_mem_nontrivialXLogicalSet`,
   `motifVec_caseStudyData1_mem_nontrivialZLogicalSet`, `xMinDistance_caseStudyCSSCode_le`,
   `zMinDistance_caseStudyCSSCode_le`, `minDistance_caseStudyCSSCode_le`,
   `two_le_xMinDistance_caseStudyCSSCode`, `two_le_zMinDistance_caseStudyCSSCode`,
   `two_le_minDistance_caseStudyCSSCode`, `xMinDistance_caseStudyCSSCode_one`,
   `zMinDistance_caseStudyCSSCode_one`, `minDistance_caseStudyCSSCode_one`,
   `caseStudy_table_params`)**: horizontal-row dual witnesses, analytical bounds
   `2 ≤ d_X, d_Z, d ≤ 2m` for all `m ≥ 1`, exact `[[36, 4, 2]]` at `m = 1`, and analytical
   parameter brackets for `m = 1, 2, 3` in Table II.

## Source correspondence

* `_analys_dir_codes8.tex`.

## Formalization Notes

None in the `2m`-weight commuting-operator construction and minimum-distance analysis.
-/

public section

namespace Papers.arxiv_2602_19057

open Finset Matrix InformationTheory

local instance instFactPrimeTwoCaseStudyMotif : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private instance instNeZeroThreeMulMotif {m : ℕ} [NeZero m] : NeZero (3 * m) :=
  ⟨Nat.mul_ne_zero (by decide) (NeZero.ne m)⟩

private instance instNeZeroSixMulMotif {m : ℕ} [NeZero m] : NeZero (6 * m) :=
  ⟨Nat.mul_ne_zero (by decide) (NeZero.ne m)⟩

private instance instNeZeroTwelveMulMotif {m : ℕ} [NeZero m] : NeZero (12 * m) :=
  ⟨Nat.mul_ne_zero (by decide) (NeZero.ne m)⟩

/-! ### Weight-`2m` commuting motif, upper/lower distance bounds, and `m = 1` exact distance -/

/-- Parametrized site `p + j • (12, 6) + b • (4, 2)` of the `(r, t)` commuting motif `S(p)`. -/
def motifPoint (m : ℕ) [NeZero m] (p : DataSite (12 * m) (6 * m)) (jb : Fin m × Bool) :
    DataSite (12 * m) (6 * m) :=
  ⟨(p.1.1 + ((4 * jb.2.toNat + 12 * jb.1.1 : ℕ) : ZMod (12 * m)),
      p.1.2 + ((2 * jb.2.toNat + 6 * jb.1.1 : ℕ) : ZMod (6 * m))), by
    rw [isDataSite_def]; dsimp only; rw [Nat.even_iff]
    have hp := Nat.even_iff.mp p.2
    have hx1 := zmod_val_add_mod_two (even_twelve_mul m) p.1.1
      ((4 * jb.2.toNat + 12 * jb.1.1 : ℕ) : ZMod (12 * m))
    have hx2 := zmod_val_intCast_mod_two (even_twelve_mul m) (4 * jb.2.toNat + 12 * jb.1.1 : ℕ)
    have hy1 := zmod_val_add_mod_two (even_six_mul m) p.1.2
      ((2 * jb.2.toNat + 6 * jb.1.1 : ℕ) : ZMod (6 * m))
    have hy2 := zmod_val_intCast_mod_two (even_six_mul m) (2 * jb.2.toNat + 6 * jb.1.1 : ℕ)
    rw [Int.cast_natCast] at hx2 hy2
    omega⟩

theorem motifPoint_injective (m : ℕ) [NeZero m] (p : DataSite (12 * m) (6 * m)) :
    Function.Injective (motifPoint m p) := by
  rintro ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ h
  have hy := add_left_cancel (congrArg (fun d : DataSite (12 * m) (6 * m) ↦ d.1.2) h)
  dsimp [motifPoint] at hy
  have hb₁ : b₁.toNat ≤ 1 := by cases b₁ <;> decide
  have hb₂ : b₂.toNat ≤ 1 := by cases b₂ <;> decide
  have hval := congrArg ZMod.val hy
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  have hbnat : b₁.toNat = b₂.toNat := by omega
  have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp_all
  exact Prod.mk.injEq _ _ _ _ ▸ ⟨Fin.ext (by omega), hb⟩

/-- Two-orbit motif support `S(p) = {p + j t, p + r + j t : 0 ≤ j < m}` of size `2m`. -/
def motifSupport (m : ℕ) [NeZero m] (p : DataSite (12 * m) (6 * m)) :
    Finset (DataSite (12 * m) (6 * m)) :=
  Finset.univ.image (motifPoint m p)

theorem motifSupport_def (m : ℕ) [NeZero m] (p : DataSite (12 * m) (6 * m)) :
    motifSupport m p = Finset.univ.image (motifPoint m p) := by rfl

/-- Exact cardinality `|S(p)| = 2 * m` for all `m ≥ 1` and all data anchors `p`. -/
theorem card_motifSupport (m : ℕ) [NeZero m] (p : DataSite (12 * m) (6 * m)) :
    (motifSupport m p).card = 2 * m := by
  rw [motifSupport_def, Finset.card_image_of_injective _ (motifPoint_injective m p),
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- Binary indicator vector of `motifSupport m p` on `DataSite (12 * m) (6 * m)`. -/
def motifVec (m : ℕ) [NeZero m] (p : DataSite (12 * m) (6 * m)) :
    DataSite (12 * m) (6 * m) → ZMod 2 :=
  fun q ↦ if q ∈ motifSupport m p then 1 else 0

theorem motifVec_def (m : ℕ) [NeZero m] (p : DataSite (12 * m) (6 * m)) :
    motifVec m p = fun q ↦ if q ∈ motifSupport m p then 1 else 0 := by rfl

@[simp, grind =]
theorem motifVec_apply (m : ℕ) [NeZero m] (p q : DataSite (12 * m) (6 * m)) :
    motifVec m p q = if q ∈ motifSupport m p then 1 else 0 := by rfl

/-- Exact Hamming weight `wt(motifVec m p) = 2 * m`. -/
theorem hammingNorm_motifVec (m : ℕ) [NeZero m] (p : DataSite (12 * m) (6 * m)) :
    hammingNorm (motifVec m p) = 2 * m := by
  change (Finset.univ.filter fun q ↦ motifVec m p q ≠ 0).card = 2 * m
  have hfilt : (Finset.univ.filter fun q ↦ motifVec m p q ≠ 0) = motifSupport m p := by
    ext q; simp [motifVec_apply]
  rw [hfilt, card_motifSupport]

private def rSubgroupHom (m : ℕ) [NeZero m] : ZMod (3 * m) →+ TorusSite (12 * m) (6 * m) where
  toFun k := (((4 * k.val : ℕ) : ZMod (12 * m)), ((2 * k.val : ℕ) : ZMod (6 * m)))
  map_zero' := by simp
  map_add' x y := by
    have hdiv := Nat.div_add_mod (x.val + y.val) (3 * m)
    have h4 : 4 * x.val + 4 * y.val = 12 * m * ((x.val + y.val) / (3 * m)) + 4 * (x + y).val := by
      rw [ZMod.val_add]; linarith
    have h2 : 2 * x.val + 2 * y.val = 6 * m * ((x.val + y.val) / (3 * m)) + 2 * (x + y).val := by
      rw [ZMod.val_add]; linarith
    have hc4 := congrArg (fun n : ℕ ↦ (n : ZMod (12 * m))) h4
    have hc2 := congrArg (fun n : ℕ ↦ (n : ZMod (6 * m))) h2
    rw [Nat.cast_add (4 * x.val), Nat.cast_add (12 * m * _), Nat.cast_mul (12 * m),
      ZMod.natCast_self, zero_mul, zero_add] at hc4
    rw [Nat.cast_add (2 * x.val), Nat.cast_add (6 * m * _), Nat.cast_mul (6 * m),
      ZMod.natCast_self, zero_mul, zero_add] at hc2
    exact Prod.ext hc4.symm hc2.symm

private lemma rSubgroupHom_apply (m : ℕ) [NeZero m] (k : ZMod (3 * m)) :
    rSubgroupHom m k = (((4 * k.val : ℕ) : ZMod (12 * m)), ((2 * k.val : ℕ) : ZMod (6 * m))) := rfl

private lemma rSubgroupHom_injective (m : ℕ) [NeZero m] :
    Function.Injective (rSubgroupHom m) := by
  intro x y h
  have hv := congrArg (fun p : TorusSite (12 * m) (6 * m) ↦ p.2.val) h
  rw [rSubgroupHom_apply, rSubgroupHom_apply] at hv
  dsimp only at hv
  rw [ZMod.val_natCast_of_lt (by have := ZMod.val_lt x; omega),
    ZMod.val_natCast_of_lt (by have := ZMod.val_lt y; omega)] at hv
  exact ZMod.val_injective (3 * m) (by omega)

private lemma mem_motifSupport_iff_rSubgroupHom {m : ℕ} [NeZero m]
    {p q : DataSite (12 * m) (6 * m)} :
    q ∈ motifSupport m p ↔
      ∃ k : ZMod (3 * m),
        q.1 - p.1 = rSubgroupHom m k ∧
          (ZMod.castHom (dvd_mul_right 3 m) (ZMod 3) k = 0 ∨
            ZMod.castHom (dvd_mul_right 3 m) (ZMod 3) k = 1) := by
  let φ3 : ZMod (3 * m) →+* ZMod 3 := ZMod.castHom (dvd_mul_right 3 m) (ZMod 3)
  have hval3 : ∀ k : ZMod (3 * m), (φ3 k).val = k.val % 3 := fun k ↦ by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  rw [motifSupport_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨j, b⟩, _, rfl⟩
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    let k : ZMod (3 * m) := ((b.toNat + 3 * j.1 : ℕ) : ZMod (3 * m))
    have hk : k.val = b.toNat + 3 * j.1 := ZMod.val_natCast_of_lt (by omega)
    refine ⟨k, ?_, ?_⟩
    · rw [rSubgroupHom_apply, hk]
      dsimp only [motifPoint]
      rw [Prod.mk_sub_mk, add_sub_cancel_left, add_sub_cancel_left]
      exact Prod.ext (congrArg Nat.cast (by ring)) (congrArg Nat.cast (by ring))
    · cases b
      · left; apply ZMod.val_injective 3; rw [hval3, hk]; simp
      · right; apply ZMod.val_injective 3; rw [hval3, hk]
        change (1 + 3 * j.1) % 3 = 1; omega
  · rintro ⟨k, hqp, hk3⟩
    have hk_lt := ZMod.val_lt k
    let j : Fin m := ⟨k.val / 3, by omega⟩
    let b : Bool := k.val % 3 == 1
    have hrem : k.val % 3 = b.toNat := by
      rcases hk3 with h0 | h1
      · have hv := congrArg ZMod.val h0; rw [hval3] at hv
        change k.val % 3 = 0 at hv; simp [b, hv]
      · have hv := congrArg ZMod.val h1; rw [hval3] at hv
        change k.val % 3 = 1 at hv; simp [b, hv]
    have hk_eq : b.toNat + 3 * j.1 = k.val := by dsimp [j]; omega
    refine ⟨(j, b), Finset.mem_univ _, Subtype.ext ?_⟩
    have hq_eq : q.1 = p.1 + rSubgroupHom m k := by
      rw [add_comm]; exact eq_add_of_sub_eq hqp
    rw [hq_eq, rSubgroupHom_apply]
    dsimp only [motifPoint]
    rw [Prod.mk_add_mk]
    exact Prod.ext
      (congrArg (p.1.1 + ·) (congrArg Nat.cast (by rw [← hk_eq]; ring)))
      (congrArg (p.1.2 + ·) (congrArg Nat.cast (by rw [← hk_eq]; ring)))

private lemma dotProduct_routeCheckRow_motifVec_eq_zero {m : ℕ} [NeZero m]
    (a : AncillaSite (12 * m) (6 * m)) (p : DataSite (12 * m) (6 * m))
    (hpar : a.1.1.val % 2 = p.1.1.val % 2) :
    routeCheckRow (12 * m) (6 * m) (even_twelve_mul m) (even_six_mul m) wordNE2NE2N a ⬝ᵥ
      motifVec m p = 0 := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  rw [routeCheckRow_def, sum_dotProduct]
  have hsingle : ∀ j : Fin wordNE2NE2N.length,
      Pi.single (translateAncillaByOffset (even_twelve_mul m) (even_six_mul m) a
        (routeOffset wordNE2NE2N j) (odd_routeOffset_sum wordNE2NE2N j.isLt)) (1 : ZMod 2) ⬝ᵥ
        motifVec m p =
      if translateAncillaByOffset (even_twelve_mul m) (even_six_mul m) a
          (routeOffset wordNE2NE2N j) (odd_routeOffset_sum wordNE2NE2N j.isLt) ∈
          motifSupport m p then 1 else 0 := fun j ↦ by
    rw [single_dotProduct, one_mul, motifVec_apply]
  simp_rw [hsingle]
  have hodd_miss : ∀ j : Fin wordNE2NE2N.length, Odd (routeOffset wordNE2NE2N j).1 →
      translateAncillaByOffset (even_twelve_mul m) (even_six_mul m) a
        (routeOffset wordNE2NE2N j) (odd_routeOffset_sum wordNE2NE2N j.isLt) ∉
        motifSupport m p := by
    intro j hj hmem
    rw [motifSupport_def, Finset.mem_image] at hmem
    obtain ⟨⟨t, b⟩, _, htb⟩ := hmem
    have hx := congrArg (fun d : DataSite (12 * m) (6 * m) ↦ d.1.1) htb
    dsimp only [motifPoint, coe_translateAncillaByOffset] at hx
    have h1 := zmod_val_add_mod_two (even_twelve_mul m) p.1.1
      ((4 * b.toNat + 12 * t.1 : ℕ) : ZMod (12 * m))
    have h2 := zmod_val_intCast_mod_two (even_twelve_mul m) (4 * b.toNat + 12 * t.1 : ℕ)
    have h3 := zmod_val_add_mod_two (even_twelve_mul m) a.1.1
      ((routeOffset wordNE2NE2N j).1 : ZMod (12 * m))
    have h4 := zmod_val_intCast_mod_two (even_twelve_mul m) (routeOffset wordNE2NE2N j).1
    have hj' := Int.odd_iff.mp hj
    rw [Int.cast_natCast] at h2
    rw [← hx] at h3
    omega
  have hlen : wordNE2NE2N.length = 7 := rfl
  let g : ℕ → DataSite (12 * m) (6 * m) := fun k ↦
    if hk : k < wordNE2NE2N.length then
      translateAncillaByOffset (even_twelve_mul m) (even_six_mul m) a
        (routeOffset wordNE2NE2N k) (odd_routeOffset_sum wordNE2NE2N hk)
    else p
  have hsum7 :
      (∑ j : Fin wordNE2NE2N.length,
        if translateAncillaByOffset (even_twelve_mul m) (even_six_mul m) a
            (routeOffset wordNE2NE2N j) (odd_routeOffset_sum wordNE2NE2N j.isLt) ∈
            motifSupport m p then (1 : ZMod 2) else 0) =
      (if g 0 ∈ motifSupport m p then 1 else 0) +
      (if g 3 ∈ motifSupport m p then 1 else 0) +
      (if g 6 ∈ motifSupport m p then 1 else 0) := by
    have hrew : (∑ j : Fin wordNE2NE2N.length,
        if translateAncillaByOffset (even_twelve_mul m) (even_six_mul m) a
            (routeOffset wordNE2NE2N j) (odd_routeOffset_sum wordNE2NE2N j.isLt) ∈
            motifSupport m p then (1 : ZMod 2) else 0) =
        ∑ k ∈ Finset.range wordNE2NE2N.length,
          if g k ∈ motifSupport m p then (1 : ZMod 2) else 0 := by
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
        (Fin.sum_univ_eq_sum_range
          (fun k ↦ if g k ∈ motifSupport m p then (1 : ZMod 2) else 0) wordNE2NE2N.length)
      simp [g, j.isLt]
    rw [hrew, hlen]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have hd1 : Odd (routeOffset wordNE2NE2N 1).1 := by decide
    have hd2 : Odd (routeOffset wordNE2NE2N 2).1 := by decide
    have hd4 : Odd (routeOffset wordNE2NE2N 4).1 := by decide
    have hd5 : Odd (routeOffset wordNE2NE2N 5).1 := by decide
    have hm1 : g 1 ∉ motifSupport m p := by
      simpa [g, hlen] using hodd_miss ⟨1, by decide⟩ hd1
    have hm2 : g 2 ∉ motifSupport m p := by
      simpa [g, hlen] using hodd_miss ⟨2, by decide⟩ hd2
    have hm4 : g 4 ∉ motifSupport m p := by
      simpa [g, hlen] using hodd_miss ⟨4, by decide⟩ hd4
    have hm5 : g 5 ∉ motifSupport m p := by
      simpa [g, hlen] using hodd_miss ⟨5, by decide⟩ hd5
    simp only [hm1, hm2, hm4, hm5, ↓reduceIte]
    abel
  rw [hsum7]
  let u : TorusSite (12 * m) (6 * m) := (a.1.1 - p.1.1, a.1.2 + 1 - p.1.2)
  have hg0 : (g 0).1 - p.1 = u := by
    have hk0 : 0 < wordNE2NE2N.length := by decide
    have hr0 : routeOffset wordNE2NE2N 0 = (0, 1) := by decide
    have hc : (g 0).1 = (a.1.1 + ((0 : ℤ) : ZMod (12 * m)), a.1.2 + ((1 : ℤ) : ZMod (6 * m))) := by
      simp [g, hk0, hr0]
    rw [hc]; ext <;> dsimp only [u, Prod.fst_sub, Prod.snd_sub] <;> push_cast <;> ring
  have hg3 : (g 3).1 - p.1 = u + rSubgroupHom m 1 := by
    have hk3 : 3 < wordNE2NE2N.length := by decide
    have hr3 : routeOffset wordNE2NE2N 3 = (4, 3) := by decide
    have hr_one : rSubgroupHom m 1 = (4, 2) := by
      rw [show (1 : ZMod (3 * m)) = ((1 : ℕ) : ZMod (3 * m)) by simp, rSubgroupHom_apply,
        ZMod.val_natCast_of_lt (show 1 < 3 * m by omega)]
      norm_num
    have hc : (g 3).1 = (a.1.1 + ((4 : ℤ) : ZMod (12 * m)), a.1.2 + ((3 : ℤ) : ZMod (6 * m))) := by
      simp [g, hk3, hr3]
    rw [hc, hr_one]
    ext <;> dsimp only [u, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] <;>
      push_cast <;> ring
  have hg6 : (g 6).1 - p.1 = u + rSubgroupHom m 2 := by
    have hk6 : 6 < wordNE2NE2N.length := by decide
    have hr6 : routeOffset wordNE2NE2N 6 = (8, 5) := by decide
    have hr_two : rSubgroupHom m 2 = (8, 4) := by
      rw [show (2 : ZMod (3 * m)) = ((2 : ℕ) : ZMod (3 * m)) by norm_num, rSubgroupHom_apply,
        ZMod.val_natCast_of_lt (show 2 < 3 * m by omega)]
      norm_num
    have hc : (g 6).1 = (a.1.1 + ((8 : ℤ) : ZMod (12 * m)), a.1.2 + ((5 : ℤ) : ZMod (6 * m))) := by
      simp [g, hk6, hr6]
    rw [hc, hr_two]
    ext <;> dsimp only [u, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] <;>
      push_cast <;> ring
  by_cases hu : ∃ k₀ : ZMod (3 * m), u = rSubgroupHom m k₀
  · obtain ⟨k₀, hk₀⟩ := hu
    let φ3 : ZMod (3 * m) →+* ZMod 3 := ZMod.castHom (dvd_mul_right 3 m) (ZMod 3)
    have hmem_c : ∀ (d : DataSite (12 * m) (6 * m)) (c : ZMod (3 * m)),
        d.1 - p.1 = u + rSubgroupHom m c →
          (d ∈ motifSupport m p ↔ φ3 k₀ + φ3 c = 0 ∨ φ3 k₀ + φ3 c = 1) := by
      intro d c hdc
      rw [mem_motifSupport_iff_rSubgroupHom, hdc, hk₀, ← map_add]
      constructor
      · rintro ⟨k, hk, hφ⟩
        have hkc : k = k₀ + c := rSubgroupHom_injective m hk.symm
        change φ3 k = 0 ∨ φ3 k = 1 at hφ
        rwa [hkc, map_add] at hφ
      · intro hφ
        refine ⟨k₀ + c, rfl, ?_⟩
        change φ3 (k₀ + c) = 0 ∨ φ3 (k₀ + c) = 1
        rwa [map_add]
    have hc0 := hmem_c (g 0) 0 (by rw [hg0, map_zero, add_zero])
    have hc3 := hmem_c (g 3) 1 hg3
    have hc6 := hmem_c (g 6) 2 hg6
    have hφ0 : φ3 0 = 0 := map_zero φ3
    have hφ1 : φ3 1 = 1 := map_one φ3
    have hφ2 : φ3 2 = 2 := map_ofNat φ3 2
    rw [hφ0] at hc0; rw [hφ1] at hc3; rw [hφ2] at hc6
    simp only [hc0, hc3, hc6]
    generalize φ3 k₀ = r3
    fin_cases r3 <;> decide
  · have hm0 : g 0 ∉ motifSupport m p := by
      rw [mem_motifSupport_iff_rSubgroupHom, hg0]; rintro ⟨k, hk, _⟩; exact hu ⟨k, hk⟩
    have hm3 : g 3 ∉ motifSupport m p := by
      rw [mem_motifSupport_iff_rSubgroupHom, hg3]
      rintro ⟨k, hk, _⟩
      exact hu ⟨k - 1, by rw [map_sub, ← hk, add_sub_cancel_right]⟩
    have hm6 : g 6 ∉ motifSupport m p := by
      rw [mem_motifSupport_iff_rSubgroupHom, hg6]
      rintro ⟨k, hk, _⟩
      exact hu ⟨k - 2, by rw [map_sub, ← hk, add_sub_cancel_right]⟩
    simp [hm0, hm3, hm6]

private lemma hxMatrix_row_eq_routeCheckRow (m : ℕ) [NeZero m]
    (a : AncillaXSite (12 * m) (6 * m) (rowAlternatingLayout (12 * m) (6 * m))) :
    (hxMatrix (12 * m) (6 * m) (even_twelve_mul m) (even_six_mul m) wordNE2NE2N
        (rowAlternatingLayout (12 * m) (6 * m))).row a =
      routeCheckRow (12 * m) (6 * m) (even_twelve_mul m) (even_six_mul m) wordNE2NE2N a.1 := by
  ext d; rw [Matrix.row_apply, hxMatrix_apply]

private lemma hzMatrix_row_eq_routeCheckRow (m : ℕ) [NeZero m]
    (b : AncillaZSite (12 * m) (6 * m) (rowAlternatingLayout (12 * m) (6 * m))) :
    (hzMatrix (12 * m) (6 * m) (even_twelve_mul m) (even_six_mul m) wordNE2NE2N
        (rowAlternatingLayout (12 * m) (6 * m))).row b =
      routeCheckRow (12 * m) (6 * m) (even_twelve_mul m) (even_six_mul m) wordNE2NE2N b.1 := by
  ext d; rw [Matrix.row_apply, hzMatrix_apply]

/-- For any data anchor `p` with even `x`-coordinate, `motifVec m p` commutes with all `Z`-checks
(`motifVec m p ∈ zCode`). -/
theorem motifVec_mem_zCode_of_even_fst (m : ℕ) [NeZero m]
    {p : DataSite (12 * m) (6 * m)} (hp : Even p.1.1.val) :
    motifVec m p ∈ (caseStudyCSSCode m).zCode := by
  rw [CSSCode.mem_zCode_iff, caseStudyCSSCode_hZ]
  ext b
  rw [Pi.zero_apply, Matrix.mulVec_apply, hzMatrix_row_eq_routeCheckRow]
  have hby := Nat.odd_iff.mp ((rowAlternatingLayout_eq_Z_iff _ _ b.1).mp b.2)
  have hba := Nat.odd_iff.mp b.1.2
  have hp' := Nat.even_iff.mp hp
  exact dotProduct_routeCheckRow_motifVec_eq_zero b.1 p (by omega)

/-- For any data anchor `p` with odd `x`-coordinate, `motifVec m p` commutes with all `X`-checks
(`motifVec m p ∈ xCode`). -/
theorem motifVec_mem_xCode_of_odd_fst (m : ℕ) [NeZero m]
    {p : DataSite (12 * m) (6 * m)} (hp : Odd p.1.1.val) :
    motifVec m p ∈ (caseStudyCSSCode m).xCode := by
  rw [CSSCode.mem_xCode_iff, caseStudyCSSCode_hX]
  ext a
  rw [Pi.zero_apply, Matrix.mulVec_apply, hxMatrix_row_eq_routeCheckRow]
  have hay := Nat.even_iff.mp ((rowAlternatingLayout_eq_X_iff _ _ a.1).mp a.2)
  have haa := Nat.odd_iff.mp a.1.2
  have hp' := Nat.odd_iff.mp hp
  exact dotProduct_routeCheckRow_motifVec_eq_zero a.1 p (by omega)

/-- Anchor `p_X = (0, 0)` on `DataSite (12 * m) (6 * m)`. -/
def caseStudyData0 (m : ℕ) : DataSite (12 * m) (6 * m) :=
  ⟨(0, 0), by rw [isDataSite_def]; dsimp only; simp⟩

/-- Anchor `p_Z = (1, 1)` on `DataSite (12 * m) (6 * m)`. -/
def caseStudyData1 (m : ℕ) [NeZero m] : DataSite (12 * m) (6 * m) :=
  ⟨(1, 1), by
    rw [isDataSite_def]; dsimp only
    have hx := zmod_val_one_mod_two (even_twelve_mul m)
    have hy := zmod_val_one_mod_two (even_six_mul m)
    rw [Nat.even_iff]; omega⟩

private def horizRowY (m : ℕ) (y₀ : ZMod (6 * m)) : DataSite (12 * m) (6 * m) → ZMod 2 :=
  fun d ↦ if d.1.2 = y₀ then 1 else 0

private lemma dotProduct_routeCheckRow_horizRowY_eq_zero {m : ℕ} [NeZero m]
    (a : AncillaSite (12 * m) (6 * m)) (y₀ : ZMod (6 * m))
    (hpar : a.1.2.val % 2 = y₀.val % 2) :
    routeCheckRow (12 * m) (6 * m) (even_twelve_mul m) (even_six_mul m) wordNE2NE2N a ⬝ᵥ
      horizRowY m y₀ = 0 := by
  rw [routeCheckRow_def, sum_dotProduct]
  have hsingle : ∀ j : Fin wordNE2NE2N.length,
      Pi.single (translateAncillaByOffset (even_twelve_mul m) (even_six_mul m) a
        (routeOffset wordNE2NE2N j) (odd_routeOffset_sum wordNE2NE2N j.isLt)) (1 : ZMod 2) ⬝ᵥ
        horizRowY m y₀ =
      if a.1.2 + ((routeOffset wordNE2NE2N j).2 : ZMod (6 * m)) = y₀ then 1 else 0 := fun j ↦ by
    rw [single_dotProduct, one_mul]; rfl
  simp_rw [hsingle]
  have hodd_ne : ∀ qy : ℤ, Odd qy → a.1.2 + (qy : ZMod (6 * m)) ≠ y₀ := by
    intro qy hqy heq
    have h1 := zmod_val_add_mod_two (even_six_mul m) a.1.2 (qy : ZMod (6 * m))
    have h2 := zmod_val_intCast_mod_two (even_six_mul m) qy
    have h3 := Int.odd_iff.mp hqy
    rw [heq] at h1; omega
  obtain ⟨r0, r1, r2, r3, r4, r5, r6⟩ :=
    (by decide :
      (routeOffset wordNE2NE2N 0).2 = 1 ∧ (routeOffset wordNE2NE2N 1).2 = 2 ∧
      (routeOffset wordNE2NE2N 2).2 = 2 ∧ (routeOffset wordNE2NE2N 3).2 = 3 ∧
      (routeOffset wordNE2NE2N 4).2 = 4 ∧ (routeOffset wordNE2NE2N 5).2 = 4 ∧
      (routeOffset wordNE2NE2N 6).2 = 5)
  have hlen : wordNE2NE2N.length = 7 := rfl
  rw [Fin.sum_univ_eq_sum_range (fun k ↦
    if a.1.2 + ((routeOffset wordNE2NE2N k).2 : ZMod (6 * m)) = y₀ then (1 : ZMod 2) else 0), hlen]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    r0, r1, r2, r3, r4, r5, r6]
  have hn0 : a.1.2 + ((1 : ℤ) : ZMod (6 * m)) ≠ y₀ := hodd_ne 1 (by decide)
  have hn3 : a.1.2 + ((3 : ℤ) : ZMod (6 * m)) ≠ y₀ := hodd_ne 3 (by decide)
  have hn6 : a.1.2 + ((5 : ℤ) : ZMod (6 * m)) ≠ y₀ := hodd_ne 5 (by decide)
  simp only [hn0, hn3, hn6, ↓reduceIte, zero_add, add_zero]
  have hpair : ∀ x : ZMod 2, x + x = 0 := by intro x; fin_cases x <;> decide
  calc _ = ((if a.1.2 + ((2 : ℤ) : ZMod (6 * m)) = y₀ then (1 : ZMod 2) else 0) +
              (if a.1.2 + ((2 : ℤ) : ZMod (6 * m)) = y₀ then 1 else 0)) +
            ((if a.1.2 + ((4 : ℤ) : ZMod (6 * m)) = y₀ then 1 else 0) +
              (if a.1.2 + ((4 : ℤ) : ZMod (6 * m)) = y₀ then 1 else 0)) := by abel
    _ = 0 := by rw [hpair, hpair, add_zero]

private lemma dotProduct_horizRowY_motifVec_eq_one {m : ℕ} [NeZero m]
    (p : DataSite (12 * m) (6 * m)) :
    horizRowY m p.1.2 ⬝ᵥ motifVec m p = 1 := by
  have heq : motifVec m p = ∑ jb : Fin m × Bool, Pi.single (motifPoint m p jb) (1 : ZMod 2) := by
    ext q
    rw [motifVec_apply, motifSupport_def, Finset.sum_apply]
    simp only [Pi.single_apply]
    by_cases hq : q ∈ Finset.univ.image (motifPoint m p)
    · simp only [hq, ↓reduceIte]
      obtain ⟨jb₀, _, rfl⟩ := Finset.mem_image.mp hq
      rw [Finset.sum_eq_single jb₀]
      · simp
      · intro jb _ hne
        have hneq : motifPoint m p jb₀ ≠ motifPoint m p jb :=
          fun h ↦ hne (motifPoint_injective m p h).symm
        simp [hneq]
      · exact fun h ↦ absurd (Finset.mem_univ jb₀) h
    · simp only [hq, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun jb _ ↦ ?_
      have hneq : q ≠ motifPoint m p jb :=
        fun h ↦ hq (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ jb))
      simp [hneq]
  rw [heq, dotProduct_sum, Finset.sum_eq_single ((⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩, false))]
  · rw [dotProduct_single, mul_one]; simp [horizRowY, motifPoint]
  · rintro ⟨j, b⟩ _ hne
    rw [dotProduct_single, mul_one]
    dsimp only [horizRowY, motifPoint]
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    have hpos : 0 < 2 * b.toNat + 6 * j.1 := by
      by_contra h0
      have hbz : b.toNat = 0 := by omega
      have hjz : j.1 = 0 := by omega
      have hbf : b = false := by cases b <;> simp_all
      exact hne (Prod.ext (Fin.ext hjz) hbf)
    have hnz : ((2 * b.toNat + 6 * j.1 : ℕ) : ZMod (6 * m)) ≠ 0 := by
      intro hz
      have hv := congrArg ZMod.val hz
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
      omega
    rw [ite_eq_right_iff]
    intro heq
    exact absurd (add_left_cancel (heq.trans (add_zero p.1.2).symm)) hnz
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- `motifVec m (caseStudyData0 m)` is a nontrivial logical `X`-operator of weight `2m`. -/
theorem motifVec_caseStudyData0_mem_nontrivialXLogicalSet (m : ℕ) [NeZero m] :
    motifVec m (caseStudyData0 m) ∈ (caseStudyCSSCode m).nontrivialXLogicalSet := by
  rw [CSSCode.mem_nontrivialXLogicalSet_iff]
  refine ⟨motifVec_mem_zCode_of_even_fst m
    (by dsimp [caseStudyData0]; rw [ZMod.val_zero]; exact Even.zero), ?_⟩
  rw [CSSCode.mem_xStabilizer_iff]
  rintro ⟨c, hc⟩
  have h1 := dotProduct_horizRowY_motifVec_eq_one (caseStudyData0 m)
  have hx0 : (caseStudyCSSCode m).hX *ᵥ horizRowY m (caseStudyData0 m).1.2 = 0 := by
    rw [caseStudyCSSCode_hX]; ext a
    rw [Pi.zero_apply, Matrix.mulVec_apply, hxMatrix_row_eq_routeCheckRow]
    have hay := Nat.even_iff.mp ((rowAlternatingLayout_eq_X_iff _ _ a.1).mp a.2)
    exact dotProduct_routeCheckRow_horizRowY_eq_zero a.1 (caseStudyData0 m).1.2
      (by dsimp [caseStudyData0]; rw [ZMod.val_zero]; omega)
  rw [dotProduct_comm, ← hc, ← Matrix.dotProduct_mulVec, hx0, dotProduct_zero] at h1
  exact zero_ne_one h1

/-- `motifVec m (caseStudyData1 m)` is a nontrivial logical `Z`-operator of weight `2m`. -/
theorem motifVec_caseStudyData1_mem_nontrivialZLogicalSet (m : ℕ) [NeZero m] :
    motifVec m (caseStudyData1 m) ∈ (caseStudyCSSCode m).nontrivialZLogicalSet := by
  rw [CSSCode.mem_nontrivialZLogicalSet_iff]
  have h1x := zmod_val_one_mod_two (even_twelve_mul m)
  have h1y := zmod_val_one_mod_two (even_six_mul m)
  refine ⟨motifVec_mem_xCode_of_odd_fst m
    (by dsimp [caseStudyData1]; rw [Nat.odd_iff]; exact h1x), ?_⟩
  rw [CSSCode.mem_zStabilizer_iff]
  rintro ⟨c, hc⟩
  have h1 := dotProduct_horizRowY_motifVec_eq_one (caseStudyData1 m)
  have hz1 : (caseStudyCSSCode m).hZ *ᵥ horizRowY m (caseStudyData1 m).1.2 = 0 := by
    rw [caseStudyCSSCode_hZ]; ext b
    rw [Pi.zero_apply, Matrix.mulVec_apply, hzMatrix_row_eq_routeCheckRow]
    have hby := Nat.odd_iff.mp ((rowAlternatingLayout_eq_Z_iff _ _ b.1).mp b.2)
    exact dotProduct_routeCheckRow_horizRowY_eq_zero b.1 (caseStudyData1 m).1.2
      (by dsimp [caseStudyData1]; omega)
  rw [dotProduct_comm, ← hc, ← Matrix.dotProduct_mulVec, hz1, dotProduct_zero] at h1
  exact zero_ne_one h1

/-- Upper bound `d_X ≤ 2m` on the `12m × 6m` case-study family for all `m ≥ 1`. -/
theorem xMinDistance_caseStudyCSSCode_le (m : ℕ) [NeZero m] :
    (caseStudyCSSCode m).xMinDistance ≤ 2 * m :=
  (CSSCode.xMinDistance_le (caseStudyCSSCode m)
    (motifVec_caseStudyData0_mem_nontrivialXLogicalSet m)).trans_eq
    (hammingNorm_motifVec m (caseStudyData0 m))

/-- Upper bound `d_Z ≤ 2m` on the `12m × 6m` case-study family for all `m ≥ 1`. -/
theorem zMinDistance_caseStudyCSSCode_le (m : ℕ) [NeZero m] :
    (caseStudyCSSCode m).zMinDistance ≤ 2 * m :=
  (CSSCode.zMinDistance_le (caseStudyCSSCode m)
    (motifVec_caseStudyData1_mem_nontrivialZLogicalSet m)).trans_eq
    (hammingNorm_motifVec m (caseStudyData1 m))

/-- Upper bound `d ≤ 2m` on the `12m × 6m` case-study family for all `m ≥ 1`. -/
theorem minDistance_caseStudyCSSCode_le (m : ℕ) [NeZero m] :
    (caseStudyCSSCode m).minDistance ≤ 2 * m :=
  (CSSCode.minDistance_le_xMinDistance (caseStudyCSSCode m)).trans
    (xMinDistance_caseStudyCSSCode_le m)

private lemma routeCheckRow_subOffsetAncilla_eq_one {m : ℕ} [NeZero m]
    (d : DataSite (12 * m) (6 * m)) (j₀ : Fin wordNE2NE2N.length) :
    routeCheckRow (12 * m) (6 * m) (even_twelve_mul m) (even_six_mul m) wordNE2NE2N
      (subOffsetAncilla d (routeOffset wordNE2NE2N j₀)
        (odd_routeOffset_sum wordNE2NE2N j₀.isLt)) d = 1 := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  rw [routeCheckRow_def, Finset.sum_apply, Finset.sum_eq_single j₀]
  · rw [Pi.single_apply, ite_eq_left_iff.mpr
      (fun h ↦ absurd ((translateAncillaByOffset_eq_iff_subOffsetAncilla _ _ _ _).mpr rfl) h)]
  · intro j _ hj
    rw [Pi.single_apply, ite_eq_right_iff]
    intro heq
    rw [translateAncillaByOffset_eq_iff_subOffsetAncilla] at heq
    have hx := congrArg (fun a : AncillaSite (12 * m) (6 * m) ↦ a.1.1) heq
    rw [coe_subOffsetAncilla, coe_subOffsetAncilla] at hx
    dsimp only at hx
    have hcast : ((routeOffset wordNE2NE2N j₀).1 : ZMod (12 * m)) =
        ((routeOffset wordNE2NE2N j).1 : ZMod (12 * m)) := by
      have := congrArg (d.1.1 - ·) hx; simpa using this
    have hnonneg : ∀ k : Fin wordNE2NE2N.length,
        0 ≤ (routeOffset wordNE2NE2N k).1 ∧ (routeOffset wordNE2NE2N k).1 ≤ 8 := by decide
    obtain ⟨h0a, h0b⟩ := hnonneg j₀
    obtain ⟨hja, hjb⟩ := hnonneg j
    have hv := congrArg ZMod.val hcast
    rw [show ((routeOffset wordNE2NE2N j₀).1 : ZMod (12 * m)) =
          (((routeOffset wordNE2NE2N j₀).1.toNat : ℕ) : ZMod (12 * m)) by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg h0a],
      show ((routeOffset wordNE2NE2N j).1 : ZMod (12 * m)) =
          (((routeOffset wordNE2NE2N j).1.toNat : ℕ) : ZMod (12 * m)) by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg hja],
      ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    have hxeq : (routeOffset wordNE2NE2N j₀).1 = (routeOffset wordNE2NE2N j).1 := by omega
    have hinj : ∀ a b : Fin wordNE2NE2N.length,
        (routeOffset wordNE2NE2N a).1 = (routeOffset wordNE2NE2N b).1 → a = b := by decide
    exact absurd (hinj j₀ j hxeq) hj.symm
  · exact fun h ↦ absurd (Finset.mem_univ j₀) h

private lemma eq_pi_single_of_hammingNorm_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → ZMod 2} (hv : hammingNorm v = 1) : ∃ d₀ : ι, v = Pi.single d₀ 1 := by
  change (Finset.univ.filter fun d ↦ v d ≠ 0).card = 1 at hv
  obtain ⟨d₀, hd₀⟩ := Finset.card_eq_one.mp hv
  refine ⟨d₀, ?_⟩
  ext d
  by_cases hd : d = d₀
  · subst hd
    have hmem : d ∈ Finset.univ.filter (fun x ↦ v x ≠ 0) := by rw [hd₀]; simp
    have hne : v d ≠ 0 := (Finset.mem_filter.mp hmem).2
    rw [Pi.single_eq_same]
    generalize hvx : v d = x at hne ⊢
    fin_cases x
    · exact absurd rfl hne
    · rfl
  · have hnmem : d ∉ Finset.univ.filter (fun x ↦ v x ≠ 0) := by rw [hd₀]; simp [hd]
    have hz : v d = 0 := by simpa using hnmem
    rw [hz, Pi.single_eq_of_ne hd]

/-- Lower bound `2 ≤ d_X` on the `12m × 6m` case-study family for all `m ≥ 1`. -/
theorem two_le_xMinDistance_caseStudyCSSCode (m : ℕ) [NeZero m] :
    2 ≤ (caseStudyCSSCode m).xMinDistance := by
  have hdim : 0 < (caseStudyCSSCode m).logicalDim := by
    rw [logicalDim_caseStudyCSSCode]; decide
  rw [CSSCode.le_xMinDistance_iff (caseStudyCSSCode m) hdim]
  intro v hv
  obtain ⟨hv_zc, hv_nstab⟩ := (CSSCode.mem_nontrivialXLogicalSet_iff (caseStudyCSSCode m)).mp hv
  have hv_z : (caseStudyCSSCode m).hZ *ᵥ v = 0 :=
    (CSSCode.mem_zCode_iff (caseStudyCSSCode m)).mp hv_zc
  have hv_ne : v ≠ 0 := fun h0 ↦ hv_nstab (h0 ▸ (caseStudyCSSCode m).xStabilizer.zero_mem)
  have hpos : 0 < hammingNorm v := hammingNorm_pos_iff.mpr hv_ne
  by_contra hlt
  obtain ⟨d₀, rfl⟩ := eq_pi_single_of_hammingNorm_eq_one (show hammingNorm v = 1 by omega)
  let j₀ : Fin wordNE2NE2N.length :=
    if Even d₀.1.2.val then ⟨0, by decide⟩ else ⟨1, by decide⟩
  let p := subOffsetAncilla d₀ (routeOffset wordNE2NE2N j₀)
    (odd_routeOffset_sum wordNE2NE2N j₀.isLt)
  have hpZ : Odd p.1.2.val := by
    rw [Nat.odd_iff]; dsimp only [p]; rw [coe_subOffsetAncilla]; dsimp only
    have h1 := zmod_val_sub_mod_two (even_six_mul m) d₀.1.2
      ((routeOffset wordNE2NE2N j₀).2 : ZMod (6 * m))
    have h2 := zmod_val_intCast_mod_two (even_six_mul m) (routeOffset wordNE2NE2N j₀).2
    by_cases hev : Even d₀.1.2.val
    · have hd := Nat.even_iff.mp hev
      have hj : (routeOffset wordNE2NE2N j₀).2 = 1 := by simp only [j₀, hev, ↓reduceIte]; decide
      rw [hj] at h1 h2 ⊢; omega
    · have hd : d₀.1.2.val % 2 = 1 := by rw [Nat.even_iff] at hev; omega
      have hj : (routeOffset wordNE2NE2N j₀).2 = 2 := by simp only [j₀, hev, ↓reduceIte]; decide
      rw [hj] at h1 h2 ⊢; omega
  let b : AncillaZSite (12 * m) (6 * m) (rowAlternatingLayout (12 * m) (6 * m)) :=
    ⟨p, (rowAlternatingLayout_eq_Z_iff _ _ p).mpr hpZ⟩
  have hb := congrFun hv_z b
  rw [caseStudyCSSCode_hZ, Pi.zero_apply, Matrix.mulVec_single_one, Matrix.col_apply,
    hzMatrix_apply] at hb
  exact one_ne_zero ((routeCheckRow_subOffsetAncilla_eq_one d₀ j₀).symm.trans hb)

/-- Lower bound `2 ≤ d_Z` on the `12m × 6m` case-study family for all `m ≥ 1`. -/
theorem two_le_zMinDistance_caseStudyCSSCode (m : ℕ) [NeZero m] :
    2 ≤ (caseStudyCSSCode m).zMinDistance := by
  have hdim : 0 < (caseStudyCSSCode m).logicalDim := by
    rw [logicalDim_caseStudyCSSCode]; decide
  rw [CSSCode.le_zMinDistance_iff (caseStudyCSSCode m) hdim]
  intro v hv
  obtain ⟨hv_xc, hv_nstab⟩ := (CSSCode.mem_nontrivialZLogicalSet_iff (caseStudyCSSCode m)).mp hv
  have hv_x : (caseStudyCSSCode m).hX *ᵥ v = 0 :=
    (CSSCode.mem_xCode_iff (caseStudyCSSCode m)).mp hv_xc
  have hv_ne : v ≠ 0 := fun h0 ↦ hv_nstab (h0 ▸ (caseStudyCSSCode m).zStabilizer.zero_mem)
  have hpos : 0 < hammingNorm v := hammingNorm_pos_iff.mpr hv_ne
  by_contra hlt
  obtain ⟨d₀, rfl⟩ := eq_pi_single_of_hammingNorm_eq_one (show hammingNorm v = 1 by omega)
  let j₀ : Fin wordNE2NE2N.length :=
    if Odd d₀.1.2.val then ⟨0, by decide⟩ else ⟨1, by decide⟩
  let p := subOffsetAncilla d₀ (routeOffset wordNE2NE2N j₀)
    (odd_routeOffset_sum wordNE2NE2N j₀.isLt)
  have hpX : Even p.1.2.val := by
    rw [Nat.even_iff]; dsimp only [p]; rw [coe_subOffsetAncilla]; dsimp only
    have h1 := zmod_val_sub_mod_two (even_six_mul m) d₀.1.2
      ((routeOffset wordNE2NE2N j₀).2 : ZMod (6 * m))
    have h2 := zmod_val_intCast_mod_two (even_six_mul m) (routeOffset wordNE2NE2N j₀).2
    by_cases hodd : Odd d₀.1.2.val
    · have hd := Nat.odd_iff.mp hodd
      have hj : (routeOffset wordNE2NE2N j₀).2 = 1 := by simp only [j₀, hodd, ↓reduceIte]; decide
      rw [hj] at h1 h2 ⊢; omega
    · have hd : d₀.1.2.val % 2 = 0 := by rw [Nat.odd_iff] at hodd; omega
      have hj : (routeOffset wordNE2NE2N j₀).2 = 2 := by simp only [j₀, hodd, ↓reduceIte]; decide
      rw [hj] at h1 h2 ⊢; omega
  let a : AncillaXSite (12 * m) (6 * m) (rowAlternatingLayout (12 * m) (6 * m)) :=
    ⟨p, (rowAlternatingLayout_eq_X_iff _ _ p).mpr hpX⟩
  have ha := congrFun hv_x a
  rw [caseStudyCSSCode_hX, Pi.zero_apply, Matrix.mulVec_single_one, Matrix.col_apply,
    hxMatrix_apply] at ha
  exact one_ne_zero ((routeCheckRow_subOffsetAncilla_eq_one d₀ j₀).symm.trans ha)

/-- Lower bound `2 ≤ d` on the `12m × 6m` case-study family for all `m ≥ 1`. -/
theorem two_le_minDistance_caseStudyCSSCode (m : ℕ) [NeZero m] :
    2 ≤ (caseStudyCSSCode m).minDistance := by
  rw [CSSCode.minDistance_eq_min]
  exact le_min (two_le_xMinDistance_caseStudyCSSCode m) (two_le_zMinDistance_caseStudyCSSCode m)

/-- Exact `X`-distance `d_X = 2` for `m = 1` (`12 × 6` torus, `[[36, 4, 2]]`). -/
theorem xMinDistance_caseStudyCSSCode_one : (caseStudyCSSCode 1).xMinDistance = 2 :=
  le_antisymm (by simpa using xMinDistance_caseStudyCSSCode_le 1)
    (two_le_xMinDistance_caseStudyCSSCode 1)

/-- Exact `Z`-distance `d_Z = 2` for `m = 1` (`12 × 6` torus, `[[36, 4, 2]]`). -/
theorem zMinDistance_caseStudyCSSCode_one : (caseStudyCSSCode 1).zMinDistance = 2 :=
  le_antisymm (by simpa using zMinDistance_caseStudyCSSCode_le 1)
    (two_le_zMinDistance_caseStudyCSSCode 1)

/-- Exact minimum distance `d = 2` for `m = 1` (`12 × 6` torus, `[[36, 4, 2]]`). -/
theorem minDistance_caseStudyCSSCode_one : (caseStudyCSSCode 1).minDistance = 2 :=
  le_antisymm (by simpa using minDistance_caseStudyCSSCode_le 1)
    (two_le_minDistance_caseStudyCSSCode 1)

/-- Parameters `(n, k, d_X, d_Z)` for `m ∈ {1, 2, 3}` on the `12m × 6m` case-study family:
exact `[[36, 4, 2]]` at `m = 1`, `n = 144, k = 4, 2 ≤ d_X, d_Z ≤ 4` at `m = 2`, and
`n = 324, k = 4, 2 ≤ d_X, d_Z ≤ 6` at `m = 3`. -/
theorem caseStudy_table_params :
    (Fintype.card (DataSite (12 * 1) (6 * 1)) = 36 ∧
      (caseStudyCSSCode 1).logicalDim = 4 ∧
      (caseStudyCSSCode 1).xMinDistance = 2 ∧
      (caseStudyCSSCode 1).zMinDistance = 2) ∧
    (Fintype.card (DataSite (12 * 2) (6 * 2)) = 144 ∧
      (caseStudyCSSCode 2).logicalDim = 4 ∧
      2 ≤ (caseStudyCSSCode 2).xMinDistance ∧ (caseStudyCSSCode 2).xMinDistance ≤ 4 ∧
      2 ≤ (caseStudyCSSCode 2).zMinDistance ∧ (caseStudyCSSCode 2).zMinDistance ≤ 4) ∧
    (Fintype.card (DataSite (12 * 3) (6 * 3)) = 324 ∧
      (caseStudyCSSCode 3).logicalDim = 4 ∧
      2 ≤ (caseStudyCSSCode 3).xMinDistance ∧ (caseStudyCSSCode 3).xMinDistance ≤ 6 ∧
      2 ≤ (caseStudyCSSCode 3).zMinDistance ∧ (caseStudyCSSCode 3).zMinDistance ≤ 6) := by
  refine ⟨⟨?_, ?_, xMinDistance_caseStudyCSSCode_one, zMinDistance_caseStudyCSSCode_one⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa using card_dataSite_caseStudy 1
  · exact logicalDim_caseStudyCSSCode 1
  · simpa using card_dataSite_caseStudy 2
  · exact logicalDim_caseStudyCSSCode 2
  · exact two_le_xMinDistance_caseStudyCSSCode 2
  · simpa using xMinDistance_caseStudyCSSCode_le 2
  · exact two_le_zMinDistance_caseStudyCSSCode 2
  · simpa using zMinDistance_caseStudyCSSCode_le 2
  · simpa using card_dataSite_caseStudy 3
  · exact logicalDim_caseStudyCSSCode 3
  · exact two_le_xMinDistance_caseStudyCSSCode 3
  · simpa using xMinDistance_caseStudyCSSCode_le 3
  · exact two_le_zMinDistance_caseStudyCSSCode 3
  · simpa using zMinDistance_caseStudyCSSCode_le 3

end Papers.arxiv_2602_19057

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon
   Lee, "Optimal Privacy-Utility Trade-Offs in LDP: Functional and Geometric Perspectives",
   arXiv:2605.02319 (v2), https://arxiv.org/abs/2605.02319. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2605_02319.CardioidModel
public import Papers.arxiv_2605_02319.GroupInvariantPUT

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Contiguous-Arc Phasor Bounds and Cyclic Orbit Angle Sums on $\mathbb{Z}_m$

Phasor geometry on $\mathbb{Z}_m$ for Section IV-B (`\label{sec:priv_PE}`) of `arXiv:2605.02319v2`:
contiguous $k$-element subsets $\{0, \dots, k - 1\} \subseteq \mathbb{Z}_m$, exact phasor norm
formula $\sin(\pi k / m) / \sin(\pi / m)$, rearrangement proof of the contiguous-arc upper bound
$\|Z_y\| \le \sin(\pi k / m) / \sin(\pi / m)$ across all $k$-element subsets and orbits, and cyclic
orbit bijection / trigonometric cancellation identities for $\|Z_y\| > 0$ when $m \ge 3$.

## Main declarations

- `Papers.«arxiv-2605.02319».contiguousZModSubset`,
  `Papers.«arxiv-2605.02319».norm_phasorSum_contiguousZModSubset`: canonical contiguous
  $k$-subset $\{0, \dots, k - 1\} \subseteq \mathbb{Z}_m$ and closed-form phasor magnitude.
- `Papers.«arxiv-2605.02319».norm_phasorSum_le`,
  `Papers.«arxiv-2605.02319».orbitPhasorNorm_le`: contiguous-arc upper bound on $\|Z_y\|$ for all
  $k$-element subsets and orbits.
- `Papers.«arxiv-2605.02319».orbitCard_eq_of_pos_orbitPhasorNorm`,
  `Papers.«arxiv-2605.02319».three_le_orbitCard_of_pos_orbitPhasorNorm`,
  `Papers.«arxiv-2605.02319».orbitPhasorNorm_eq_zero_of_orbitCard_le_two`: faithful $\mathbb{Z}_m$
  action on non-canceling orbits (`|O| = m ≥ 3` whenever $\|Z_y\| > 0$).
- `Papers.«arxiv-2605.02319».sum_cos_optAngle_sub_eq_zero`,
  `Papers.«arxiv-2605.02319».sum_cos_sq_optAngle_sub_eq`: first- and second-harmonic orbit angle
  cancellation identities $\sum_{y \in \mathcal{O}} \cos(a^*(y) - \theta) = 0$ and
  $\sum_{y \in \mathcal{O}} \cos^2(a^*(y) - \theta) = |\mathcal{O}| / 2$.

## Source correspondence

From `2611_main_single.tex` (`arXiv:2605.02319v2`), Section IV-B
(`\label{sec:priv_PE}`):

- Contiguous-$k$-arc maximization: `contiguousZModSubset`, `norm_phasorSum_contiguousZModSubset`,
  `norm_phasorSum_le`, `orbitPhasorNorm_le`.
- Orbit cardinality dichotomy and uniform-circle identities: `orbitCard_eq_of_pos_orbitPhasorNorm`,
  `three_le_orbitCard_of_pos_orbitPhasorNorm`, `orbitPhasorNorm_eq_zero_of_orbitCard_le_two`,
  `sum_cos_optAngle_sub_eq_zero`, `sum_cos_sq_optAngle_sub_eq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_02319

open scoped BigOperators Real

/-! ### 1. Contiguous $k$-subset phasor magnitude and upper bound -/

/-- Canonical contiguous $k$-element subset $\{0, 1, \dots, k - 1\} \subseteq \mathbb{Z}_m$
($1 \le k < m$). -/
def contiguousZModSubset (m k : ℕ) [NeZero m] (hk₁ : 1 ≤ k) (hk₂ : k < m) :
    ProperSubset (ZMod m) :=
  ⟨(Finset.range k).image (Nat.cast : ℕ → ZMod m),
    ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk₁, Nat.cast_zero⟩⟩,
    fun huniv ↦ by
      have hcard : ((Finset.range k).image (Nat.cast : ℕ → ZMod m)).card ≤ k :=
        Finset.card_image_le.trans_eq (Finset.card_range k)
      have hu := congrArg Finset.card huniv
      simp only [Finset.card_univ, ZMod.card] at hu
      omega⟩

@[simp, grind =] theorem mem_contiguousZModSubset_iff (m k : ℕ) [NeZero m]
    (hk₁ : 1 ≤ k) (hk₂ : k < m) (x : ZMod m) :
    x ∈ (contiguousZModSubset m k hk₁ hk₂).1 ↔ x.val < k := by
  dsimp [contiguousZModSubset]
  rw [Finset.mem_image]
  refine ⟨?_, fun hx ↦ ⟨x.val, Finset.mem_range.mpr hx, ZMod.natCast_zmod_val x⟩⟩
  rintro ⟨a, ha, rfl⟩
  rw [Finset.mem_range] at ha
  rwa [ZMod.val_natCast_of_lt (ha.trans hk₂)]

@[simp, grind =] theorem card_contiguousZModSubset (m k : ℕ) [NeZero m]
    (hk₁ : 1 ≤ k) (hk₂ : k < m) :
    (contiguousZModSubset m k hk₁ hk₂).1.card = k := by
  dsimp [contiguousZModSubset]
  rw [Finset.card_image_of_injOn ?_, Finset.card_range]
  intro a ha b hb hab
  rw [Finset.coe_range, Set.mem_Iio] at ha hb
  have hv := congrArg ZMod.val hab
  rwa [ZMod.val_natCast_of_lt (ha.trans hk₂), ZMod.val_natCast_of_lt (hb.trans hk₂)] at hv

private lemma norm_one_sub_exp_ofReal_mul_I (α : ℝ) :
    ‖1 - Complex.exp ((α : ℂ) * Complex.I)‖ = 2 * |Real.sin (α / 2)| := by
  have hfac : 1 - Complex.exp ((α : ℂ) * Complex.I) =
      Complex.exp (((α / 2 : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((-(α / 2) : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((α / 2 : ℝ) : ℂ) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have h1 : (((α / 2 : ℝ) : ℂ) * Complex.I) + (((-(α / 2) : ℝ) : ℂ) * Complex.I) = 0 := by
      push_cast; ring
    have h2 : (((α / 2 : ℝ) : ℂ) * Complex.I) + (((α / 2 : ℝ) : ℂ) * Complex.I) =
        (α : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, h2, Complex.exp_zero]
  have hdiff : Complex.exp (((-(α / 2) : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((α / 2 : ℝ) : ℂ) * Complex.I) =
      (((-2 * Real.sin (α / 2) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hfac, hdiff, Complex.norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_mul,
    Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_pos two_pos]

/-- Closed-form phasor magnitude on `contiguousZModSubset` (Section IV-B, `\label{sec:priv_PE}`):
$\|Z_{\{0, \dots, k-1\}}\| = \frac{\sin(\pi k / m)}{\sin(\pi / m)}$. -/
theorem norm_phasorSum_contiguousZModSubset (m k : ℕ) [NeZero m]
    (hk₁ : 1 ≤ k) (hk₂ : k < m) :
    ‖phasorSum m (contiguousZModSubset m k hk₁ hk₂).1‖ =
      Real.sin (Real.pi * k / m) / Real.sin (Real.pi / m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
  let ω : ℂ := Complex.exp (((2 * Real.pi / m : ℝ) : ℂ) * Complex.I)
  have hsum : phasorSum m (contiguousZModSubset m k hk₁ hk₂).1 = ∑ j ∈ Finset.range k, ω ^ j := by
    rw [phasorSum_def]
    dsimp [contiguousZModSubset]
    rw [Finset.sum_image ?_]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ZMod.val_natCast_of_lt ((Finset.mem_range.mp hj).trans hk₂), ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    · intro a ha b hb hab
      rw [Finset.coe_range, Set.mem_Iio] at ha hb
      have hv := congrArg ZMod.val hab
      rwa [ZMod.val_natCast_of_lt (ha.trans hk₂), ZMod.val_natCast_of_lt (hb.trans hk₂)] at hv
  have hgeom : (1 - ω) * phasorSum m (contiguousZModSubset m k hk₁ hk₂).1 = 1 - ω ^ k := by
    rw [hsum, mul_comm, geom_sum_mul_neg]
  have hnorm_eq := congrArg norm hgeom
  rw [Complex.norm_mul] at hnorm_eq
  have hωk : ω ^ k = Complex.exp (((2 * Real.pi * k / m : ℝ) : ℂ) * Complex.I) := by
    dsimp [ω]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hL : ‖1 - ω‖ = 2 * Real.sin (Real.pi / m) := by
    have h := norm_one_sub_exp_ofReal_mul_I (2 * Real.pi / m)
    have hdiv : (2 * Real.pi / m) / 2 = Real.pi / m := by ring
    have hsin : 0 < Real.sin (Real.pi / m) :=
      Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hm_pos)
        (div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < m)))
    rw [hdiv, abs_of_pos hsin] at h
    exact h
  have hR : ‖1 - ω ^ k‖ = 2 * Real.sin (Real.pi * k / m) := by
    rw [hωk]
    have h := norm_one_sub_exp_ofReal_mul_I (2 * Real.pi * k / m)
    have hdiv : (2 * Real.pi * k / m) / 2 = Real.pi * k / m := by ring
    have hpos : 0 < Real.pi * k / m :=
      div_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr (by omega))) hm_pos
    have hlt : Real.pi * k / m < Real.pi := by
      rw [div_lt_iff₀ hm_pos]
      exact mul_lt_mul_of_pos_left (by exact_mod_cast hk₂) Real.pi_pos
    rw [hdiv, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hpos hlt)] at h
    exact h
  rw [hL, hR] at hnorm_eq
  have hsin_pos : 0 < Real.sin (Real.pi / m) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hm_pos)
      (div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < m)))
  exact eq_div_of_mul_eq hsin_pos.ne' (by linarith)

private lemma antitone_fin_sum_le_init {m k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ m)
    {f : Fin m → ℝ} (hf : Antitone f) {S : Finset (Fin m)} (hS : S.card = k) :
    ∑ i ∈ S, f i ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k), f i := by
  classical
  let K : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ i.1 < k)
  have hK : K.card = k := by
    let e : Fin k ≃ {i : Fin m // i ∈ K} :=
      { toFun := fun j ↦ ⟨⟨j.1, j.2.trans_le hk₂⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩
        invFun := fun i ↦ ⟨i.1.1, (Finset.mem_filter.mp i.2).2⟩
        left_inv := fun _ ↦ Fin.ext rfl
        right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
    rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fin]
  have hcard_eq : (S \ K).card = (K \ S).card := by
    have h1 := Finset.card_sdiff_add_card_inter S K
    have h2 := Finset.card_sdiff_add_card_inter K S
    rw [Finset.inter_comm K S] at h2
    omega
  let i₀ : Fin m := ⟨k - 1, by omega⟩
  have hSK : ∑ i ∈ S \ K, f i ≤ ((S \ K).card : ℝ) * f i₀ := by
    calc ∑ i ∈ S \ K, f i
        ≤ ∑ _i ∈ S \ K, f i₀ := Finset.sum_le_sum fun i hi ↦ hf <| by
          have hnot : i ∉ K := (Finset.mem_sdiff.mp hi).2
          simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
          exact Fin.mk_le_mk.mpr (by omega)
      _ = ((S \ K).card : ℝ) * f i₀ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hKS : ((K \ S).card : ℝ) * f i₀ ≤ ∑ j ∈ K \ S, f j := by
    calc ((K \ S).card : ℝ) * f i₀
        = ∑ _j ∈ K \ S, f i₀ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ K \ S, f j := Finset.sum_le_sum fun j hj ↦ hf <| by
          have hmem : j ∈ K := (Finset.mem_sdiff.mp hj).1
          simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          exact Fin.mk_le_mk.mpr (by omega)
  have hdiff : ∑ i ∈ S \ K, f i ≤ ∑ j ∈ K \ S, f j := hSK.trans (hcard_eq ▸ hKS)
  have hS_split : ∑ i ∈ S \ K, f i + ∑ i ∈ S ∩ K, f i = ∑ i ∈ S, f i := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S K), Finset.sdiff_union_inter]
  have hK_split : ∑ j ∈ K \ S, f j + ∑ j ∈ S ∩ K, f j = ∑ j ∈ K, f j := by
    rw [Finset.inter_comm S K, ← Finset.sum_union (Finset.disjoint_sdiff_inter K S),
      Finset.sdiff_union_inter]
  linarith [hdiff, hS_split, hK_split]

private def offsetInt (j : ℕ) : ℤ :=
  if j % 2 = 0 then -((j / 2 : ℕ) : ℤ) else (((j + 1) / 2 : ℕ) : ℤ)

private lemma offsetInt_two_mul_bounds {m j : ℕ} (hj : j < m) :
    -((m : ℤ) - 1) ≤ 2 * offsetInt j ∧ 2 * offsetInt j ≤ m := by
  dsimp [offsetInt]; split_ifs <;> omega

private noncomputable def offsetZModEquiv (m : ℕ) [NeZero m] : Fin m ≃ ZMod m :=
  Equiv.ofBijective (fun j : Fin m ↦ (offsetInt j.1 : ZMod m)) <|
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun j₁ j₂ h ↦ by
      have hdvd : (m : ℤ) ∣ offsetInt j₁.1 - offsetInt j₂.1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]; exact h
      have hb1 := offsetInt_two_mul_bounds j₁.2
      have hb2 := offsetInt_two_mul_bounds j₂.2
      have hlt : |offsetInt j₁.1 - offsetInt j₂.1| < m := abs_lt.mpr (by omega)
      have heq : offsetInt j₁.1 = offsetInt j₂.1 :=
        sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hdvd hlt)
      dsimp [offsetInt] at heq
      split_ifs at heq with h1 h2 h2 <;> exact Fin.ext (by omega),
      by simp [ZMod.card]⟩

private lemma image_init_offsetZModEquiv (m k : ℕ) [NeZero m] (hk₁ : 1 ≤ k) (hk₂ : k < m) :
    (Finset.univ.filter (fun j : Fin m ↦ j.1 < k)).image (offsetZModEquiv m) =
      (actProperSubset (Multiplicative.ofAdd (-(((k - 1) / 2 : ℕ) : ZMod m)))
        (contiguousZModSubset m k hk₁ hk₂)).1 := by
  ext x
  rw [Finset.mem_image, mem_actProperSubset_iff, mem_contiguousZModSubset_iff]
  have hlhs : (∃ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k), offsetZModEquiv m j = x) ↔
      (∃ j : Fin m, j.1 < k ∧ (offsetInt j.1 : ZMod m) = x) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have hrhs : (Multiplicative.ofAdd (-(((k - 1) / 2 : ℕ) : ZMod m)))⁻¹ • x =
      (((k - 1) / 2 : ℕ) : ZMod m) + x := by
    change (Multiplicative.ofAdd (-(((k - 1) / 2 : ℕ) : ZMod m)))⁻¹.toAdd + x = _
    rw [toAdd_inv, toAdd_ofAdd, neg_neg]
  rw [hlhs, hrhs]
  constructor
  · rintro ⟨j, hjk, rfl⟩
    let q₀ : ℕ := (k - 1) / 2
    have hsum : 0 ≤ (q₀ : ℤ) + offsetInt j.1 ∧ (q₀ : ℤ) + offsetInt j.1 < k := by
      dsimp [q₀, offsetInt]; split_ifs <;> omega
    let t : ℕ := ((q₀ : ℤ) + offsetInt j.1).toNat
    have ht_eq : (t : ℤ) = (q₀ : ℤ) + offsetInt j.1 := Int.toNat_of_nonneg hsum.1
    have hcast : (q₀ : ZMod m) + (offsetInt j.1 : ZMod m) = (t : ZMod m) := by
      have h1 := congrArg (Int.cast : ℤ → ZMod m) ht_eq
      rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast] at h1
      exact h1.symm
    change ((q₀ : ZMod m) + (offsetInt j.1 : ZMod m)).val < k
    rw [hcast, ZMod.val_natCast_of_lt (by omega)]
    omega
  · intro hx
    let q₀ : ℕ := (k - 1) / 2
    change ((q₀ : ZMod m) + x).val < k at hx
    let s : ℕ := ((q₀ : ZMod m) + x).val
    let d : ℤ := (s : ℤ) - (q₀ : ℤ)
    have hdx : (d : ZMod m) = x := by
      dsimp [d, s]
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
      ring
    by_cases hd0 : d ≤ 0
    · let j : ℕ := 2 * (-d).toNat
      have hj_lt : j < k := by dsimp [j, d, q₀]; omega
      refine ⟨⟨j, hj_lt.trans hk₂⟩, hj_lt, ?_⟩
      rw [← hdx]; congr 1
      dsimp [offsetInt, j]
      have hmod : (2 * (-d).toNat) % 2 = 0 := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hmod h]; omega
    · let j : ℕ := 2 * d.toNat - 1
      have hj_lt : j < k := by dsimp [j, d, q₀]; omega
      refine ⟨⟨j, hj_lt.trans hk₂⟩, hj_lt, ?_⟩
      rw [← hdx]; congr 1
      dsimp [offsetInt, j]
      have hmod : (2 * d.toNat - 1) % 2 ≠ 0 := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmod]; omega

private lemma cos_two_pi_div_eq_of_intCast {m : ℕ} [NeZero m] {z : ℤ} {x : ZMod m}
    (hz : (z : ZMod m) = x) (r : ℝ) :
    Real.cos (2 * Real.pi * (x.val : ℝ) / m - r) =
      Real.cos (2 * Real.pi * (z : ℝ) / m - r) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hdvd : (m : ℤ) ∣ ((x.val : ℤ) - z) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
      ZMod.natCast_zmod_val, hz, sub_self]
  rcases hdvd with ⟨q, hq⟩
  have hval : (x.val : ℝ) = (z : ℝ) + (m : ℝ) * (q : ℝ) := by
    exact_mod_cast (by linarith : (x.val : ℤ) = z + m * q)
  have harg : 2 * Real.pi * (x.val : ℝ) / m - r =
      (2 * Real.pi * (z : ℝ) / m - r) + (q : ℝ) * (2 * Real.pi) := by
    rw [hval]; field_simp [hm0]; ring
  rw [harg, Real.cos_add_int_mul_two_pi]

private lemma cos_offsetZModEquiv_eq (m : ℕ) [NeZero m] (j : Fin m) (r : ℝ) :
    Real.cos (2 * Real.pi * ((offsetZModEquiv m j).val : ℝ) / m - r) =
      Real.cos (if j.1 % 2 = 0 then Real.pi * (j.1 : ℝ) / m + r
        else Real.pi * ((j.1 + 1 : ℕ) : ℝ) / m - r) := by
  rw [cos_two_pi_div_eq_of_intCast (x := offsetZModEquiv m j) rfl r]
  dsimp [offsetInt]
  split_ifs with h2
  · have hj2 : ((j.1 / 2 : ℕ) : ℝ) * 2 = j.1 := by exact_mod_cast (by omega : j.1 / 2 * 2 = j.1)
    rw [← Real.cos_neg]; congr 1
    push_cast
    calc -(2 * Real.pi * -((j.1 / 2 : ℕ) : ℝ) / m - r)
        = Real.pi * (((j.1 / 2 : ℕ) : ℝ) * 2) / m + r := by ring
      _ = Real.pi * (j.1 : ℝ) / m + r := by rw [hj2]
  · have hj2 : (((j.1 + 1) / 2 : ℕ) : ℝ) * 2 = (j.1 + 1 : ℕ) := by
      exact_mod_cast (by omega : (j.1 + 1) / 2 * 2 = j.1 + 1)
    congr 1
    calc 2 * Real.pi * (((j.1 + 1) / 2 : ℕ) : ℝ) / m - r
        = Real.pi * ((((j.1 + 1) / 2 : ℕ) : ℝ) * 2) / m - r := by ring
      _ = Real.pi * ((j.1 + 1 : ℕ) : ℝ) / m - r := by rw [hj2]

private lemma antitone_cos_offsetZModEquiv (m : ℕ) (hm : 2 ≤ m) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ Real.pi / m) :
    let _ : NeZero m := ⟨by omega⟩
    Antitone fun j : Fin m ↦ Real.cos (2 * Real.pi * ((offsetZModEquiv m j).val : ℝ) / m - r) := by
  intro hm_nz
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let α : ℕ → ℝ := fun j ↦
    if j % 2 = 0 then Real.pi * (j : ℝ) / m + r else Real.pi * ((j + 1 : ℕ) : ℝ) / m - r
  have hcos : ∀ j : Fin m,
      Real.cos (2 * Real.pi * ((offsetZModEquiv m j).val : ℝ) / m - r) = Real.cos (α j.1) :=
    fun j ↦ cos_offsetZModEquiv_eq m j r
  have hmono : ∀ j : ℕ, α j ≤ α (j + 1) := fun j ↦ by
    dsimp [α]
    rcases Nat.mod_two_eq_zero_or_one j with h | h
    · have h1 : (j + 1) % 2 = 1 := by omega
      simp only [h, h1, ↓reduceIte, Nat.one_ne_zero]
      have hstep : Real.pi * ((j + 1 + 1 : ℕ) : ℝ) / m - Real.pi * (j : ℝ) / m =
          2 * (Real.pi / m) := by push_cast; ring
      linarith
    · have h1 : (j + 1) % 2 = 0 := by omega
      simp only [h, h1, ↓reduceIte, Nat.one_ne_zero]
      linarith
  have hα_mono : Monotone α := monotone_nat_of_le_succ hmono
  intro j₁ j₂ hj
  dsimp only
  rw [hcos j₁, hcos j₂]
  refine Real.cos_le_cos_of_nonneg_of_le_pi ?_ ?_ (hα_mono hj)
  · dsimp [α]
    split_ifs
    · positivity
    · have hpi : Real.pi / m ≤ Real.pi * ((j₁.1 + 1 : ℕ) : ℝ) / m := by
        refine div_le_div_of_nonneg_right ?_ hm_pos.le
        exact le_mul_of_one_le_right Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ j₁.1 + 1))
      linarith
  · dsimp [α]
    split_ifs
    · have hj_le : (j₂.1 : ℝ) ≤ (m : ℝ) - 1 := by
        have h : (j₂.1 : ℝ) + 1 ≤ m := by exact_mod_cast j₂.2
        linarith
      have h1 : Real.pi * (j₂.1 : ℝ) / m ≤ Real.pi * (m - 1) / m :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hj_le Real.pi_pos.le) hm_pos.le
      have h2 : Real.pi * (m - 1) / m + Real.pi / m = Real.pi := by field_simp [hm_pos.ne']; ring
      linarith
    · have hj_le : ((j₂.1 + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast (by omega : j₂.1 + 1 ≤ m)
      have h1 : Real.pi * ((j₂.1 + 1 : ℕ) : ℝ) / m ≤ Real.pi * m / m :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hj_le Real.pi_pos.le) hm_pos.le
      have h2 : Real.pi * m / m = Real.pi := by field_simp [hm_pos.ne']
      linarith

private lemma sum_cos_le_contiguous_of_nonneg_le {m k : ℕ} (hm : 2 ≤ m)
    (hk₁ : 1 ≤ k) (hk₂ : k < m) (y : Finset (ZMod m)) (hy : y.card = k)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ Real.pi / m) :
    let _ : NeZero m := ⟨by omega⟩
    ∃ g : Multiplicative (ZMod m),
      ∑ x ∈ y, Real.cos (2 * Real.pi * (x.val : ℝ) / m - r) ≤
        ∑ x ∈ (actProperSubset g (contiguousZModSubset m k hk₁ hk₂)).1,
          Real.cos (2 * Real.pi * (x.val : ℝ) / m - r) := by
  classical
  intro hm_nz
  let e := offsetZModEquiv m
  let S : Finset (Fin m) := y.image e.symm
  have hS_card : S.card = k := by
    rw [Finset.card_image_of_injective _ e.symm.injective, hy]
  have hy_eq : S.image e = y := by ext x; simp [S, e]
  have hsum_y : ∑ x ∈ y, Real.cos (2 * Real.pi * (x.val : ℝ) / m - r) =
      ∑ j ∈ S, Real.cos (2 * Real.pi * ((e j).val : ℝ) / m - r) := by
    rw [← hy_eq, Finset.sum_image (fun a _ b _ h ↦ e.injective h)]
  have hle := antitone_fin_sum_le_init hk₁ hk₂.le
    (antitone_cos_offsetZModEquiv m hm hr0 hr1) hS_card
  let g := Multiplicative.ofAdd (-(((k - 1) / 2 : ℕ) : ZMod m))
  have himg := image_init_offsetZModEquiv m k hk₁ hk₂
  have hsum_g : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k),
      Real.cos (2 * Real.pi * ((e j).val : ℝ) / m - r) =
      ∑ x ∈ (actProperSubset g (contiguousZModSubset m k hk₁ hk₂)).1,
        Real.cos (2 * Real.pi * (x.val : ℝ) / m - r) := by
    rw [← himg, Finset.sum_image (fun a _ b _ h ↦ e.injective h)]
  exact ⟨g, hsum_y ▸ hle.trans_eq hsum_g⟩

private lemma cos_sub_shift_zmod {m : ℕ} [NeZero m] (x : ZMod m) (j₀ : ℤ) (θ : ℝ) :
    Real.cos (2 * Real.pi * (x.val : ℝ) / m - θ) =
      Real.cos (2 * Real.pi * ((x - (j₀ : ZMod m)).val : ℝ) / m -
        (θ - 2 * Real.pi * (j₀ : ℝ) / m)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hz : (((x.val : ℤ) - j₀ : ℤ) : ZMod m) = x - (j₀ : ZMod m) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [cos_two_pi_div_eq_of_intCast hz]
  congr 1
  push_cast; field_simp [hm0]; ring

private lemma cos_neg_zmod {m : ℕ} [NeZero m] (u : ZMod m) (r : ℝ) :
    Real.cos (2 * Real.pi * (u.val : ℝ) / m - r) =
      Real.cos (2 * Real.pi * ((-u).val : ℝ) / m - (-r)) := by
  have hz : ((-(u.val : ℤ) : ℤ) : ZMod m) = -u := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [cos_two_pi_div_eq_of_intCast hz, ← Real.cos_neg]
  congr 1; push_cast; ring

private lemma sum_cos_le_contiguous {m k : ℕ} (hm : 2 ≤ m) (hk₁ : 1 ≤ k) (hk₂ : k < m)
    (y : Finset (ZMod m)) (hy : y.card = k) (θ : ℝ) :
    let _ : NeZero m := ⟨by omega⟩
    ∃ g : Multiplicative (ZMod m),
      ∑ x ∈ y, Real.cos (2 * Real.pi * (x.val : ℝ) / m - θ) ≤
        ∑ x ∈ (actProperSubset g (contiguousZModSubset m k hk₁ hk₂)).1,
          Real.cos (2 * Real.pi * (x.val : ℝ) / m - θ) := by
  classical
  intro hm_nz
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let j₀ : ℤ := ⌊(m : ℝ) * θ / (2 * Real.pi) + 1 / 2⌋
  let r₀ : ℝ := θ - 2 * Real.pi * (j₀ : ℝ) / m
  have hj₀_lo : (j₀ : ℝ) ≤ (m : ℝ) * θ / (2 * Real.pi) + 1 / 2 := Int.floor_le _
  have hj₀_hi : (m : ℝ) * θ / (2 * Real.pi) + 1 / 2 < (j₀ : ℝ) + 1 := Int.lt_floor_add_one _
  have hEq : 2 * Real.pi / m * ((m : ℝ) * θ / (2 * Real.pi) - j₀) = r₀ := by
    dsimp [r₀]; field_simp [hm_pos.ne', Real.two_pi_pos.ne']
  have hr₀_lo : -(Real.pi / m) ≤ r₀ := by
    have hlo : -1 / 2 ≤ (m : ℝ) * θ / (2 * Real.pi) - j₀ := by linarith
    have hmul := mul_le_mul_of_nonneg_left hlo (div_pos Real.two_pi_pos hm_pos).le
    calc -(Real.pi / m) = 2 * Real.pi / m * (-1 / 2) := by ring
      _ ≤ r₀ := hmul.trans_eq hEq
  have hr₀_hi : r₀ ≤ Real.pi / m := by
    have hhi : (m : ℝ) * θ / (2 * Real.pi) - j₀ ≤ 1 / 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hhi (div_pos Real.two_pi_pos hm_pos).le
    calc r₀ = 2 * Real.pi / m * ((m : ℝ) * θ / (2 * Real.pi) - j₀) := hEq.symm
      _ ≤ 2 * Real.pi / m * (1 / 2) := hmul
      _ = Real.pi / m := by ring
  let shift (z : ZMod m) : ZMod m := z - (j₀ : ZMod m)
  have hshift_inj : Function.Injective shift := sub_left_injective
  by_cases hr_nonneg : 0 ≤ r₀
  · let y' : Finset (ZMod m) := y.image shift
    have hy' : y'.card = k := by rw [Finset.card_image_of_injective _ hshift_inj, hy]
    obtain ⟨g₀, hg₀⟩ :=
      sum_cos_le_contiguous_of_nonneg_le hm hk₁ hk₂ y' hy' hr_nonneg hr₀_hi
    let g := Multiplicative.ofAdd (j₀ : ZMod m) * g₀
    have hmap : (actProperSubset g (contiguousZModSubset m k hk₁ hk₂)).1 =
        (actProperSubset g₀ (contiguousZModSubset m k hk₁ hk₂)).1.image (· + (j₀ : ZMod m)) := by
      ext x
      rw [mem_actProperSubset_iff, Finset.mem_image]
      refine ⟨fun hx ↦ ⟨x - (j₀ : ZMod m), (mem_actProperSubset_iff g₀ _ _).mpr ?_,
          sub_add_cancel x _⟩, ?_⟩
      · have hsm : g⁻¹ • x = g₀⁻¹ • (x - (j₀ : ZMod m)) := by
          change -g.toAdd + x = -g₀.toAdd + (x - (j₀ : ZMod m))
          dsimp [g]; ring
        rwa [← hsm]
      · rintro ⟨u, hu, rfl⟩
        rw [mem_actProperSubset_iff] at hu
        have hsm : g⁻¹ • (u + (j₀ : ZMod m)) = g₀⁻¹ • u := by
          change -g.toAdd + (u + (j₀ : ZMod m)) = -g₀.toAdd + u
          dsimp [g]; ring
        rwa [hsm]
    refine ⟨g, ?_⟩
    have hL : ∑ x ∈ y, Real.cos (2 * Real.pi * (x.val : ℝ) / m - θ) =
        ∑ u ∈ y', Real.cos (2 * Real.pi * (u.val : ℝ) / m - r₀) := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ hshift_inj h)]
      exact Finset.sum_congr rfl fun x _ ↦ cos_sub_shift_zmod x j₀ θ
    have hR : ∑ u ∈ (actProperSubset g₀ (contiguousZModSubset m k hk₁ hk₂)).1,
          Real.cos (2 * Real.pi * (u.val : ℝ) / m - r₀) =
        ∑ x ∈ (actProperSubset g (contiguousZModSubset m k hk₁ hk₂)).1,
          Real.cos (2 * Real.pi * (x.val : ℝ) / m - θ) := by
      rw [hmap, Finset.sum_image (fun _ _ _ _ h ↦ add_left_injective _ h)]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simpa [shift] using (cos_sub_shift_zmod (u + (j₀ : ZMod m)) j₀ θ).symm
    exact hL ▸ hg₀.trans_eq hR
  · have hr_neg_pos : 0 ≤ -r₀ := by linarith
    have hr_neg_le : -r₀ ≤ Real.pi / m := by linarith
    let fNeg (z : ZMod m) : ZMod m := -(z - (j₀ : ZMod m))
    have hfNeg_inj : Function.Injective fNeg := fun _ _ h ↦ sub_left_injective (neg_inj.mp h)
    let y' : Finset (ZMod m) := y.image fNeg
    have hy' : y'.card = k := by rw [Finset.card_image_of_injective _ hfNeg_inj, hy]
    obtain ⟨g₀, hg₀⟩ :=
      sum_cos_le_contiguous_of_nonneg_le hm hk₁ hk₂ y' hy' hr_neg_pos hr_neg_le
    let g := Multiplicative.ofAdd ((j₀ : ZMod m) - g₀.toAdd - ((k - 1 : ℕ) : ZMod m))
    have hmap : (actProperSubset g (contiguousZModSubset m k hk₁ hk₂)).1 =
        (actProperSubset g₀ (contiguousZModSubset m k hk₁ hk₂)).1.image
          (fun u ↦ -u + (j₀ : ZMod m)) := by
      ext x
      rw [mem_actProperSubset_iff, Finset.mem_image, mem_contiguousZModSubset_iff]
      refine ⟨fun hx ↦ ?_, ?_⟩
      · refine ⟨-(x - (j₀ : ZMod m)), (mem_actProperSubset_iff g₀ _ _).mpr ?_, by ring⟩
        rw [mem_contiguousZModSubset_iff]
        let t := (g⁻¹ • x).val
        have ht : t < k := hx
        have heq : g₀⁻¹ • -(x - (j₀ : ZMod m)) = ((k - 1 - t : ℕ) : ZMod m) := by
          have hgx' : -(g.toAdd) + x = (t : ZMod m) := (ZMod.natCast_zmod_val _).symm
          have hk_cast : ((k - 1 - t : ℕ) : ZMod m) =
              ((k - 1 : ℕ) : ZMod m) - (t : ZMod m) := by
            exact_mod_cast Nat.cast_sub (by omega : t ≤ k - 1)
          rw [hk_cast]
          change -(g₀.toAdd) + -(x - (j₀ : ZMod m)) = _
          rw [← hgx']
          dsimp [g]
          ring
        rw [heq, ZMod.val_natCast_of_lt (by omega)]
        omega
      · rintro ⟨u, hu, rfl⟩
        rw [mem_actProperSubset_iff, mem_contiguousZModSubset_iff] at hu
        let t := (g₀⁻¹ • u).val
        have ht : t < k := hu
        have hgu : g₀⁻¹ • u = (t : ZMod m) := (ZMod.natCast_zmod_val _).symm
        have heq : g⁻¹ • (-u + (j₀ : ZMod m)) = ((k - 1 - t : ℕ) : ZMod m) := by
          have hk_cast : ((k - 1 - t : ℕ) : ZMod m) =
              ((k - 1 : ℕ) : ZMod m) - (t : ZMod m) := by
            exact_mod_cast Nat.cast_sub (by omega : t ≤ k - 1)
          rw [hk_cast, ← hgu]
          change -g.toAdd + (-u + ↑j₀) = ↑(k - 1) - (-g₀.toAdd + u)
          dsimp [g]
          ring
        rw [heq, ZMod.val_natCast_of_lt (by omega)]
        omega
    refine ⟨g, ?_⟩
    have hL : ∑ x ∈ y, Real.cos (2 * Real.pi * (x.val : ℝ) / m - θ) =
        ∑ v ∈ y', Real.cos (2 * Real.pi * (v.val : ℝ) / m - (-r₀)) := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ hfNeg_inj h)]
      exact Finset.sum_congr rfl fun x _ ↦
        (cos_sub_shift_zmod x j₀ θ).trans (cos_neg_zmod _ _)
    have hR : ∑ u ∈ (actProperSubset g₀ (contiguousZModSubset m k hk₁ hk₂)).1,
          Real.cos (2 * Real.pi * (u.val : ℝ) / m - (-r₀)) =
        ∑ x ∈ (actProperSubset g (contiguousZModSubset m k hk₁ hk₂)).1,
          Real.cos (2 * Real.pi * (x.val : ℝ) / m - θ) := by
      rw [hmap, Finset.sum_image (fun a b _ _ h ↦ neg_inj.mp (add_left_injective _ h))]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [cos_sub_shift_zmod (-u + (j₀ : ZMod m)) j₀ θ,
        show -u + (j₀ : ZMod m) - (j₀ : ZMod m) = -u by ring, cos_neg_zmod]
      dsimp [r₀]; ring_nf
    exact hL ▸ hg₀.trans_eq hR

/-- Contiguous $k$-subset upper bound on the complex phasor magnitude (Section IV-B):
for any $k$-element subset $y \subseteq \mathbb{Z}_m$ ($1 \le k < m$, $m \ge 2$),
$\|Z_y\| \le \frac{\sin(\pi k / m)}{\sin(\pi / m)}$. -/
theorem norm_phasorSum_le (m : ℕ) (hm : 2 ≤ m) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < m)
    (y : Finset (ZMod m)) (hy : y.card = k) :
    ‖phasorSum m y‖ ≤ Real.sin (Real.pi * k / m) / Real.sin (Real.pi / m) := by
  have hm_nz : NeZero m := ⟨by omega⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  by_cases h0 : ‖phasorSum m y‖ = 0
  · rw [h0]
    have hnum : 0 < Real.sin (Real.pi * k / m) := by
      refine Real.sin_pos_of_pos_of_lt_pi
        (div_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr (by omega))) hm_pos) ?_
      rw [div_lt_iff₀ hm_pos]
      exact mul_lt_mul_of_pos_left (by exact_mod_cast hk₂) Real.pi_pos
    have hden : 0 < Real.sin (Real.pi / m) :=
      Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hm_pos)
        (div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < m)))
    exact div_nonneg hnum.le hden.le
  · obtain ⟨g, hg⟩ := sum_cos_le_contiguous hm hk₁ hk₂ y hy (optAngle m y).1
    calc ‖phasorSum m y‖
        = ∑ x ∈ y, Real.cos (2 * Real.pi * (x.val : ℝ) / m - (optAngle m y).1) :=
          (sum_cos_sub_optAngle m y).symm
      _ ≤ ∑ x ∈ (actProperSubset g (contiguousZModSubset m k hk₁ hk₂)).1,
            Real.cos (2 * Real.pi * (x.val : ℝ) / m - (optAngle m y).1) := hg
      _ ≤ ‖phasorSum m (actProperSubset g (contiguousZModSubset m k hk₁ hk₂)).1‖ :=
          sum_cos_le_norm_phasorSum m _ _
      _ = ‖phasorSum m (contiguousZModSubset m k hk₁ hk₂).1‖ :=
          norm_phasorSum_actProperSubset g _
      _ = Real.sin (Real.pi * k / m) / Real.sin (Real.pi / m) :=
          norm_phasorSum_contiguousZModSubset m k hk₁ hk₂

/-- Orbit-level contiguous-arc upper bound on `orbitPhasorNorm`. -/
theorem orbitPhasorNorm_le (m : ℕ) (hm : 2 ≤ m) [NeZero m]
    (O : ProperSubsetOrbit (Multiplicative (ZMod m)) (ZMod m)) :
    orbitPhasorNorm m O ≤
      Real.sin (Real.pi * (orbitSubsetSize O : ℝ) / m) / Real.sin (Real.pi / m) := by
  obtain ⟨y⟩ := instNonemptyProperSubsetOrbitMem O
  rw [← orbitPhasorNorm_eq_norm_phasorSum y]
  have hk₁ := one_le_orbitSubsetSize O
  have hk₂ : orbitSubsetSize O < m := by simpa [ZMod.card] using orbitSubsetSize_lt_card O
  have hy_card : y.1.1.card = orbitSubsetSize O := by
    rw [← orbitSubsetSize_mk (G := Multiplicative (ZMod m)), y.2]
  exact norm_phasorSum_le m hm hk₁ hk₂ y.1.1 hy_card

/-! ### 2. Orbit cardinality dichotomy and trigonometric sums over $a^*(y)$ -/

private noncomputable def zmodOrbitMemEquiv (m : ℕ) [NeZero m]
    {O : ProperSubsetOrbit (Multiplicative (ZMod m)) (ZMod m)}
    (hO : 0 < orbitPhasorNorm m O) (y₀ : ProperSubsetOrbitMem O) :
    ZMod m ≃ ProperSubsetOrbitMem O :=
  let f : ZMod m → ProperSubsetOrbitMem O := fun g ↦
    ⟨actProperSubset (Multiplicative.ofAdd g) y₀.1,
      (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨Multiplicative.ofAdd g, rfl⟩)).trans y₀.2⟩
  Equiv.ofBijective f
    ⟨fun g₁ g₂ hEq ↦ by
      let g : ZMod m := g₁ - g₂
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
      have hact : actProperSubset (Multiplicative.ofAdd g) y₀.1 = y₀.1 := by
        have h1 : actProperSubset (Multiplicative.ofAdd g₁) y₀.1 =
            actProperSubset (Multiplicative.ofAdd g₂) y₀.1 := congrArg Subtype.val hEq
        have h2 := congrArg (actProperSubset (Multiplicative.ofAdd (-g₂))) h1
        rw [← actProperSubset_mul, ← actProperSubset_mul] at h2
        have hg_eq : Multiplicative.ofAdd (-g₂) * Multiplicative.ofAdd g₁ =
            Multiplicative.ofAdd g := by
          rw [← ofAdd_add, neg_add_eq_sub]
        have h1_eq : Multiplicative.ofAdd (-g₂) * Multiplicative.ofAdd g₂ =
            (1 : Multiplicative (ZMod m)) := by
          rw [← ofAdd_add, neg_add_cancel, ofAdd_zero]
        rw [hg_eq, h1_eq, actProperSubset_one] at h2
        exact h2
      have hphas :
          Complex.exp (2 * Real.pi * Complex.I * (g.val : ℝ) / m) * phasorSum m y₀.1.1 =
            phasorSum m y₀.1.1 := by
        have h := phasorSum_actProperSubset (Multiplicative.ofAdd g) y₀.1
        rw [hact, toAdd_ofAdd] at h
        exact h.symm
      have hy₀_ne : phasorSum m y₀.1.1 ≠ 0 := by
        rw [← norm_ne_zero_iff, orbitPhasorNorm_eq_norm_phasorSum y₀]
        exact hO.ne'
      have hexp1 : Complex.exp (2 * Real.pi * Complex.I * (g.val : ℝ) / m) = 1 := by
        have hmul : (Complex.exp (2 * Real.pi * Complex.I * (g.val : ℝ) / m) - 1) *
            phasorSum m y₀.1.1 = 0 := by
          linear_combination hphas
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hy₀_ne)
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
      have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : ((g.val : ℂ) / m) = (k : ℂ) := by
        apply mul_right_cancel₀ h2pi_ne
        calc ((g.val : ℂ) / m) * (2 * Real.pi * Complex.I)
            = 2 * Real.pi * Complex.I * (g.val : ℝ) / m := by push_cast; ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
      have hdivR : (g.val : ℝ) / m = (k : ℝ) := by
        rw [← Complex.ofReal_natCast g.val, ← Complex.ofReal_natCast m, ← Complex.ofReal_div,
          ← Complex.ofReal_intCast k, Complex.ofReal_inj] at hdiv
        exact hdiv
      have hg_lt : (g.val : ℝ) / m < 1 := (div_lt_one hm_pos).mpr (by exact_mod_cast ZMod.val_lt g)
      have hg_nn : 0 ≤ (g.val : ℝ) / m := div_nonneg (Nat.cast_nonneg _) hm_pos.le
      have hk0 : k = 0 := by
        have hk_ge : (0 : ℤ) ≤ k := by exact_mod_cast (hdivR ▸ hg_nn)
        have hk_lt : k < (1 : ℤ) := by exact_mod_cast (hdivR ▸ hg_lt)
        omega
      have hgval0 : g.val = 0 := by
        rw [hk0, Int.cast_zero, div_eq_zero_iff] at hdivR
        exact Nat.cast_eq_zero.mp (hdivR.resolve_right hm_pos.ne')
      have hg0 : g = 0 := by
        rw [← ZMod.natCast_zmod_val g, hgval0, Nat.cast_zero]
      exact sub_eq_zero.mp hg0,
     fun y ↦ by
      have hrel : @MulAction.orbitRel (Multiplicative (ZMod m)) (ProperSubset (ZMod m)) _
          (instMulActionProperSubset (Multiplicative (ZMod m)) (ZMod m)) y.1 y₀.1 :=
        Quotient.exact (y.2.trans y₀.2.symm)
      obtain ⟨h, hh⟩ := MulAction.orbitRel_apply.mp hrel
      exact ⟨h.toAdd, Subtype.ext (by change h • y₀.1 = y.1; exact hh)⟩⟩

/-- When $\|Z_y\| > 0$, the cyclic $\mathbb{Z}_m$ stabilizer of $y \in \mathcal{O}$ is trivial,
so $|\mathcal{O}| = m$. -/
theorem orbitCard_eq_of_pos_orbitPhasorNorm {m : ℕ} [NeZero m]
    {O : ProperSubsetOrbit (Multiplicative (ZMod m)) (ZMod m)}
    (hO : 0 < orbitPhasorNorm m O) :
    orbitCard O = m := by
  obtain ⟨y₀⟩ := instNonemptyProperSubsetOrbitMem O
  rw [orbitCard_def, ← Fintype.card_congr (zmodOrbitMemEquiv m hO y₀), ZMod.card]

/-- Whenever $\|Z_y\| > 0$ on $\mathbb{Z}_m$ ($m \ge 3$), the orbit has size $|\mathcal{O}| \ge 3$
(Section IV-B). -/
theorem three_le_orbitCard_of_pos_orbitPhasorNorm {m : ℕ} (hm : 3 ≤ m) [NeZero m]
    {O : ProperSubsetOrbit (Multiplicative (ZMod m)) (ZMod m)}
    (hO : 0 < orbitPhasorNorm m O) :
    3 ≤ orbitCard O := by
  rw [orbitCard_eq_of_pos_orbitPhasorNorm hO]
  exact hm

/-- Contrapositive orbit-size dichotomy (Section IV-B): for $m \ge 3$, every proper-subset
orbit of size $|\mathcal{O}| \le 2$ satisfies $\|Z_y\| = 0$. -/
theorem orbitPhasorNorm_eq_zero_of_orbitCard_le_two {m : ℕ} (hm : 3 ≤ m) [NeZero m]
    {O : ProperSubsetOrbit (Multiplicative (ZMod m)) (ZMod m)}
    (hcard : orbitCard O ≤ 2) :
    orbitPhasorNorm m O = 0 := by
  obtain ⟨y⟩ := instNonemptyProperSubsetOrbitMem O
  have hnn : 0 ≤ orbitPhasorNorm m O := by
    rw [← orbitPhasorNorm_eq_norm_phasorSum y]; exact norm_nonneg _
  by_contra hne
  have hpos : 0 < orbitPhasorNorm m O := lt_of_le_of_ne hnn (Ne.symm hne)
  have h3 := three_le_orbitCard_of_pos_orbitPhasorNorm hm hpos
  omega

private lemma cos_optAngle_sub_eq_of_act {m : ℕ} [NeZero m]
    {O : ProperSubsetOrbit (Multiplicative (ZMod m)) (ZMod m)}
    (hO : 0 < orbitPhasorNorm m O) (y₀ : ProperSubsetOrbitMem O) (g : ZMod m) (θ : ℝ) :
    Real.cos ((optAngle m (actProperSubset (Multiplicative.ofAdd g) y₀.1).1).1 - θ) =
      Real.cos (2 * Real.pi * (g.val : ℝ) / m + ((optAngle m y₀.1.1).1 - θ)) := by
  let y : ProperSubset (ZMod m) := actProperSubset (Multiplicative.ofAdd g) y₀.1
  have hy₀_pos : 0 < ‖phasorSum m y₀.1.1‖ := by
    rwa [orbitPhasorNorm_eq_norm_phasorSum y₀]
  have hy_pos : 0 < ‖phasorSum m y.1‖ := by
    dsimp only [y]
    rwa [norm_phasorSum_actProperSubset]
  have hL_arg : Complex.I * (((optAngle m y.1).1 - θ : ℝ) : ℂ) =
      Complex.I * ((optAngle m y.1).1 : ℂ) + (-Complex.I * (θ : ℂ)) := by
    push_cast; ring
  have hR_arg : (((2 * Real.pi * (g.val : ℝ) / m + ((optAngle m y₀.1.1).1 - θ) : ℝ) : ℂ) *
        Complex.I) =
      (2 * Real.pi * Complex.I * (g.val : ℝ) / m) + Complex.I * ((optAngle m y₀.1.1).1 : ℂ) +
        (-Complex.I * (θ : ℂ)) := by
    push_cast; ring
  have hexp_eq : Complex.exp (((((optAngle m y.1).1 - θ) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((2 * Real.pi * (g.val : ℝ) / m + ((optAngle m y₀.1.1).1 - θ) : ℝ) : ℂ) *
        Complex.I) := by
    rw [mul_comm (((((optAngle m y.1).1 - θ) : ℝ) : ℂ)) Complex.I, hL_arg, hR_arg,
      Complex.exp_add, Complex.exp_add, Complex.exp_add, exp_I_mul_optAngle m y.1 hy_pos,
      exp_I_mul_optAngle m y₀.1.1 hy₀_pos]
    dsimp only [y]
    rw [phasorSum_actProperSubset (Multiplicative.ofAdd g) y₀.1, toAdd_ofAdd, Complex.norm_mul]
    have hnorm1 : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (g.val : ℝ) / (m : ℂ))‖ = 1 := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (g.val : ℝ) / (m : ℂ) =
          ((2 * Real.pi * (g.val : ℝ) / m : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hnorm1, one_mul]
    ring
  have hre := congrArg Complex.re hexp_eq
  rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re] at hre
  exact hre

/-- First-harmonic orbit cancellation (Section IV-B): for $m \ge 3$ and $\|Z_y\| > 0$,
$\sum_{y \in \mathcal{O}} \cos(a^*(y) - \theta) = 0$. -/
theorem sum_cos_optAngle_sub_eq_zero {m : ℕ} (hm : 3 ≤ m) [NeZero m]
    {O : ProperSubsetOrbit (Multiplicative (ZMod m)) (ZMod m)}
    (hO : 0 < orbitPhasorNorm m O) (θ : ℝ) :
    ∑ y : ProperSubsetOrbitMem O, Real.cos ((optAngle m y.1.1).1 - θ) = 0 := by
  obtain ⟨y₀⟩ := instNonemptyProperSubsetOrbitMem O
  rw [← (zmodOrbitMemEquiv m hO y₀).sum_comp]
  have hterm : ∀ g : ZMod m,
      Real.cos ((optAngle m (zmodOrbitMemEquiv m hO y₀ g).1.1).1 - θ) =
        Real.cos (2 * Real.pi * (g.val : ℝ) / m + ((optAngle m y₀.1.1).1 - θ)) := fun g ↦
    cos_optAngle_sub_eq_of_act hO y₀ g θ
  simp_rw [hterm]
  exact sum_zmod_cos_eq_zero (by omega) ((optAngle m y₀.1.1).1 - θ)

/-- Second-harmonic orbit identity (Section IV-B): for $m \ge 3$ and $\|Z_y\| > 0$,
$\sum_{y \in \mathcal{O}} \cos^2(a^*(y) - \theta) = |\mathcal{O}| / 2$. -/
theorem sum_cos_sq_optAngle_sub_eq {m : ℕ} (hm : 3 ≤ m) [NeZero m]
    {O : ProperSubsetOrbit (Multiplicative (ZMod m)) (ZMod m)}
    (hO : 0 < orbitPhasorNorm m O) (θ : ℝ) :
    ∑ y : ProperSubsetOrbitMem O, Real.cos ((optAngle m y.1.1).1 - θ) ^ 2 =
      (orbitCard O : ℝ) / 2 := by
  obtain ⟨y₀⟩ := instNonemptyProperSubsetOrbitMem O
  rw [← (zmodOrbitMemEquiv m hO y₀).sum_comp]
  have hterm : ∀ g : ZMod m,
      Real.cos ((optAngle m (zmodOrbitMemEquiv m hO y₀ g).1.1).1 - θ) ^ 2 =
        1 / 2 + Real.cos (2 * Real.pi * ((2 : ℕ) : ℝ) * (g.val : ℝ) / m +
          2 * ((optAngle m y₀.1.1).1 - θ)) / 2 := fun g ↦ by
    have hcos_eq : Real.cos ((optAngle m (zmodOrbitMemEquiv m hO y₀ g).1.1).1 - θ) =
        Real.cos (2 * Real.pi * (g.val : ℝ) / m + ((optAngle m y₀.1.1).1 - θ)) :=
      cos_optAngle_sub_eq_of_act hO y₀ g θ
    rw [hcos_eq]
    have hsq : ∀ t : ℝ, Real.cos t ^ 2 = 1 / 2 + Real.cos (2 * t) / 2 := fun t ↦ by
      linarith [Real.cos_two_mul t]
    rw [hsq]
    exact congrArg (fun u ↦ 1 / 2 + Real.cos u / 2) (by push_cast; ring)
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_div,
    sum_zmod_cos_nat_mul_eq_zero (c := 2) (by omega) hm (2 * ((optAngle m y₀.1.1).1 - θ)),
    zero_div, add_zero, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    orbitCard_eq_of_pos_orbitPhasorNorm hO]
  ring

end Papers.arxiv_2605_02319

end

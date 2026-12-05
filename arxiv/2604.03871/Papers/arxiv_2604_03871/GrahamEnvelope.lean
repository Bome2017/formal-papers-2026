module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianwei Li, Daniel Ovalle, Barnabas Poczos,
   Carl Laird, Ignacio Grossmann, Javier Pena, "Efficient Convexification of Kolmogorov-Arnold
   Networks with Polynomial Functional Forms Via a Continuous Graham Scan Approach",
   arXiv:2604.03871, https://arxiv.org/abs/2604.03871. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_03871.GrahamScan

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv

/-!
# Graham Envelope Exactness, Query Complexity, and Piecewise Structure

Formalizes the Graham envelope `grahamEnvelope` (`\eqref{graham.env}`), Theorem
`\label{thm:graham}` (convexity, exactness `grahamEnvelope = convexEnv`, and `O(n^2)` bitangent
query bound), and Remark `\label{rk:piecewise-bitan}` of `arXiv:2604.03871`.
-/

public section

namespace Papers.arxiv_2604_03871

open Set Filter Topology Polynomial

private theorem getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem getD_hi_lt_lo_of_pairwise {CI : List ClosedInterval}
    (hpw : CI.Pairwise (fun I₁ I₂ ↦ I₁.hi < I₂.lo)) {a b : ℕ} (hab : a < b) (hb : b < CI.length) :
    (CI.getD a fallbackInterval).hi < (CI.getD b fallbackInterval).lo := by
  rw [List.pairwise_iff_getElem] at hpw
  rw [getD_eq_getElem CI fallbackInterval (hab.trans hb), getD_eq_getElem CI fallbackInterval hb]
  exact hpw a b (hab.trans hb) hb hab
/-! ### 4. Graham Envelope (`\eqref{graham.env}`), Theorem `\label{thm:graham}`,
and Remark `\label{rk:piecewise-bitan}` -/

/-- Canonical left contact point `x^L ∈ I₁.toSet` where `bitanFn` touches `p.eval`. -/
noncomputable def bitanContactLeft (p : Polynomial ℝ) (I₁ I₂ : ClosedInterval) : ℝ :=
  if h : I₁.hi < I₂.lo then
    Classical.choose (isBitangent_bitanFn p I₁.le I₂.le h).2.1
  else I₁.lo

/-- Canonical right contact point `x^U ∈ I₂.toSet` where `bitanFn` touches `p.eval`. -/
noncomputable def bitanContactRight (p : Polynomial ℝ) (I₁ I₂ : ClosedInterval) : ℝ :=
  if h : I₁.hi < I₂.lo then
    Classical.choose (isBitangent_bitanFn p I₁.le I₂.le h).2.2
  else I₂.hi

theorem bitanContactLeft_spec (p : Polynomial ℝ) {I₁ I₂ : ClosedInterval} (h : I₁.hi < I₂.lo) :
    bitanContactLeft p I₁ I₂ ∈ I₁.toSet ∧
      bitanFn p I₁.lo I₁.hi I₂.lo I₂.hi (bitanContactLeft p I₁ I₂) =
        p.eval (bitanContactLeft p I₁ I₂) := by
  dsimp only [bitanContactLeft]; split_ifs
  exact Classical.choose_spec (isBitangent_bitanFn p I₁.le I₂.le h).2.1

theorem bitanContactRight_spec (p : Polynomial ℝ) {I₁ I₂ : ClosedInterval} (h : I₁.hi < I₂.lo) :
    bitanContactRight p I₁ I₂ ∈ I₂.toSet ∧
      bitanFn p I₁.lo I₁.hi I₂.lo I₂.hi (bitanContactRight p I₁ I₂) =
        p.eval (bitanContactRight p I₁ I₂) := by
  dsimp only [bitanContactRight]; split_ifs
  exact Classical.choose_spec (isBitangent_bitanFn p I₁.le I₂.le h).2.2

/-- Graham envelope `e_{\mathcal{I}} p` (`\eqref{graham.env}`): evaluates to the bitangent
`bitanFn p I_a.lo I_a.hi I_b.lo I_b.hi x` when `x` lies strictly between the contact points
`(x_t^L, x_t^U)` of some stack entry `(a, b)` in `continuousGrahamScan p xL xU h`, and to
`p.eval x` otherwise. -/
noncomputable def grahamEnvelope (p : Polynomial ℝ) (xL xU : ℝ) (h : xL ≤ xU) (x : ℝ) : ℝ :=
  let CI := convexIntervals p xL xU h
  let S := continuousGrahamScan p xL xU h
  match S.find? (fun e ↦
      let Ia := CI.getD e.1 fallbackInterval
      let Ib := CI.getD e.2 fallbackInterval
      decide (bitanContactLeft p Ia Ib < x ∧ x < bitanContactRight p Ia Ib)) with
  | some e =>
      let Ia := CI.getD e.1 fallbackInterval
      let Ib := CI.getD e.2 fallbackInterval
      bitanFn p Ia.lo Ia.hi Ib.lo Ib.hi x
  | none => p.eval x


private theorem grahamEnvelope_eq_of_not_mem_open (p : Polynomial ℝ) (xL xU : ℝ) (h : xL ≤ xU)
    (x : ℝ)
    (hnot : ∀ e ∈ continuousGrahamScan p xL xU h,
      let CI := convexIntervals p xL xU h
      let Ia := CI.getD e.1 fallbackInterval
      let Ib := CI.getD e.2 fallbackInterval
      ¬ (bitanContactLeft p Ia Ib < x ∧ x < bitanContactRight p Ia Ib)) :
    grahamEnvelope p xL xU h x = p.eval x := by
  dsimp only [grahamEnvelope]
  set CI := convexIntervals p xL xU h
  set S := continuousGrahamScan p xL xU h
  cases hfind : S.find? (fun e ↦
      let Ia := CI.getD e.1 fallbackInterval
      let Ib := CI.getD e.2 fallbackInterval
      decide (bitanContactLeft p Ia Ib < x ∧ x < bitanContactRight p Ia Ib)) with
  | none => rfl
  | some e =>
      exfalso
      have he_mem := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      simp only [decide_eq_true_eq] at hpred
      exact hnot e he_mem hpred

private theorem grahamEnvelope_eq_of_exists_mem_open (p : Polynomial ℝ) (xL xU : ℝ) (h : xL ≤ xU)
    (x : ℝ)
    (hex : ∃ e ∈ continuousGrahamScan p xL xU h,
      let CI := convexIntervals p xL xU h
      let Ia := CI.getD e.1 fallbackInterval
      let Ib := CI.getD e.2 fallbackInterval
      bitanContactLeft p Ia Ib < x ∧ x < bitanContactRight p Ia Ib) :
    ∃ e ∈ continuousGrahamScan p xL xU h,
      let CI := convexIntervals p xL xU h
      let Ia := CI.getD e.1 fallbackInterval
      let Ib := CI.getD e.2 fallbackInterval
      bitanContactLeft p Ia Ib < x ∧ x < bitanContactRight p Ia Ib ∧
        grahamEnvelope p xL xU h x = bitanFn p Ia.lo Ia.hi Ib.lo Ib.hi x := by
  dsimp only [grahamEnvelope]
  set CI := convexIntervals p xL xU h
  set S := continuousGrahamScan p xL xU h
  have hsome : (S.find? (fun e ↦
      let Ia := CI.getD e.1 fallbackInterval
      let Ib := CI.getD e.2 fallbackInterval
      decide (bitanContactLeft p Ia Ib < x ∧ x < bitanContactRight p Ia Ib))).isSome = true := by
    rw [List.find?_isSome]
    rcases hex with ⟨e, he_mem, hpred⟩
    exact ⟨e, he_mem, decide_eq_true hpred⟩
  obtain ⟨e, hfind⟩ := Option.isSome_iff_exists.mp hsome
  have he_mem := List.mem_of_find?_eq_some hfind
  have hpred := List.find?_some hfind
  simp only [decide_eq_true_eq] at hpred
  refine ⟨e, he_mem, hpred.1, hpred.2, ?_⟩
  rw [hfind]

/-- Theorem `\label{thm:graham}` (minorization): `grahamEnvelope` lies below `p.eval` on
`[xL, xU]`. -/
theorem grahamEnvelope_le (p : Polynomial ℝ) (xL xU : ℝ) (h : xL ≤ xU) :
    ∀ x ∈ Icc xL xU, grahamEnvelope p xL xU h x ≤ p.eval x := by
  intro x _
  by_cases hex : ∃ e ∈ continuousGrahamScan p xL xU h,
      let CI := convexIntervals p xL xU h
      let Ia := CI.getD e.1 fallbackInterval
      let Ib := CI.getD e.2 fallbackInterval
      bitanContactLeft p Ia Ib < x ∧ x < bitanContactRight p Ia Ib
  · obtain ⟨e, he_mem, hlt1, hlt2, heq⟩ := grahamEnvelope_eq_of_exists_mem_open p xL xU h x hex
    rw [heq]
    set CI := convexIntervals p xL xU h
    rcases continuousGrahamScan_inv p xL xU h with ⟨_, hnil⟩ | ⟨_, _, _, _, hbnds, _, hmins, _⟩
    · rw [hnil] at he_mem
      simp at he_mem
    · obtain ⟨hab, hb_le⟩ := hbnds e he_mem
      have h12 : (CI.getD e.1 fallbackInterval).hi < (CI.getD e.2 fallbackInterval).lo :=
        getD_hi_lt_lo_of_pairwise (convexIntervals_pairwise_lt p xL xU h) hab (by omega)
      have hxL_mem := (bitanContactLeft_spec p h12).1
      have hxU_mem := (bitanContactRight_spec p h12).1
      exact hmins e he_mem x ⟨hxL_mem.1.trans hlt1.le, hlt2.le.trans hxU_mem.2⟩
  · push Not at hex
    rw [grahamEnvelope_eq_of_not_mem_open p xL xU h x hex]

private theorem affine_secant_eq {s c x y : ℝ} (hxy : x ≠ y) :
    ((s * y + c) - (s * x + c)) / (y - x) = s := by
  have hsub : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hring : (s * y + c) - (s * x + c) = s * (y - x) := by ring
  rw [hring, mul_div_cancel_right₀ _ hsub]

private theorem convexOn_Icc_union_of_secant_le {g : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c)
    (hg1 : ConvexOn ℝ (Icc a b) g) (hg2 : ConvexOn ℝ (Icc b c) g)
    (hsec : a < b → b < c → ∃ s : ℝ,
      (∀ x ∈ Ico a b, (g b - g x) / (b - x) ≤ s) ∧
      (∀ y ∈ Ioc b c, s ≤ (g y - g b) / (y - b))) :
    ConvexOn ℝ (Icc a c) g := by
  refine ⟨convex_Icc a c, fun x hx y hy u v hu hv huv ↦ ?_⟩
  wlog hxy : x ≤ y generalizing x y u v
  · have hswap := this y hy x hx v u hv hu (by linarith) (le_of_not_ge hxy)
    simpa [add_comm, mul_comm] using hswap
  rcases le_or_gt x b with hxb | hbx
  · rcases le_or_gt y b with hyb | hby
    · exact hg1.2 ⟨hx.1, hxb⟩ ⟨hy.1, hyb⟩ hu hv huv
    · rcases eq_or_lt_of_le hxb with rfl | hxb_lt
      · exact hg2.2 ⟨le_rfl, hbc⟩ ⟨hby.le, hy.2⟩ hu hv huv
      · rcases eq_or_lt_of_le hu with rfl | hu_pos
        · simp [show v = 1 by linarith]
        · rcases eq_or_lt_of_le hv with rfl | hv_pos
          · simp [show u = 1 by linarith]
          · have hab_lt : a < b := by linarith [hx.1, hxb_lt]
            have hbc_lt : b < c := by linarith [hby, hy.2]
            obtain ⟨s, hsl, hsr⟩ := hsec hab_lt hbc_lt
            have hgx : g b ≤ g x + s * (b - x) := by
              have h1 := (div_le_iff₀ (sub_pos.mpr hxb_lt)).mp (hsl x ⟨hx.1, hxb_lt⟩)
              linarith
            have hgy : g b ≤ g y - s * (y - b) := by
              have h1 := (le_div_iff₀ (sub_pos.mpr hby)).mp (hsr y ⟨hby, hy.2⟩)
              linarith
            set z := u * x + v * y
            rcases le_or_gt z b with hzb | hbz
            · set α := (b - z) / (b - x)
              have hbx_pos : 0 < b - x := sub_pos.mpr hxb_lt
              have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hzb) hbx_pos.le
              have hx_lt_z : x < z := by
                have hdiff : x - z = v * (x - y) := by
                  dsimp [z]
                  calc x - (u * x + v * y) = (u + v) * x - (u * x + v * y) := by rw [huv, one_mul]
                    _ = v * (x - y) := by ring
                have hneg := mul_neg_of_pos_of_neg hv_pos (sub_neg.mpr (hxb_lt.trans hby))
                linarith
              have h1α0 : 0 ≤ 1 - α := by
                dsimp [α]; rw [sub_nonneg, div_le_one hbx_pos]; linarith [hx_lt_z]
              have hz_comb : α * x + (1 - α) * b = z := by
                dsimp [α]; field_simp [hbx_pos.ne']; ring
              have hg_z := hg1.2 ⟨hx.1, hxb_lt.le⟩ ⟨hab, le_rfl⟩ hα0 h1α0 (add_sub_cancel α 1)
              simp only [smul_eq_mul, hz_comb] at hg_z
              have hu_sub_α : (u - α) * (b - x) = v * (y - b) := by
                dsimp [α, z]; field_simp [hbx_pos.ne']
                calc u * (b - x) - (b - (u * x + v * y))
                    = v * y - b * (1 - u) := by ring
                  _ = v * y - b * v := by rw [← huv]; ring
                  _ = v * (y - b) := by ring
              have hu_ge_α : 0 ≤ u - α :=
                nonneg_of_mul_nonneg_left
                  (by rw [hu_sub_α]; exact (mul_pos hv_pos (sub_pos.mpr hby)).le) hbx_pos
              have hid : α * g x + (1 - α) * g b = α * g x + (u - α) * g b + v * g b := by
                have : 1 - α = (u - α) + v := by linarith
                rw [this]; ring
              have hlin : α * g x + (1 - α) * g b ≤ u * g x + v * g y := by
                calc α * g x + (1 - α) * g b
                    = α * g x + (u - α) * g b + v * g b := hid
                  _ ≤ α * g x + (u - α) * (g x + s * (b - x)) + v * (g y - s * (y - b)) := by
                      nlinarith [mul_le_mul_of_nonneg_left hgx hu_ge_α,
                        mul_le_mul_of_nonneg_left hgy hv]
                  _ = u * g x + v * g y + s * ((u - α) * (b - x) - v * (y - b)) := by ring
                  _ = u * g x + v * g y := by rw [hu_sub_α, sub_self, mul_zero, add_zero]
              exact hg_z.trans hlin
            · set β := (z - b) / (y - b)
              have hyb_pos : 0 < y - b := sub_pos.mpr hby
              have hβ0 : 0 ≤ β := div_nonneg (sub_nonneg.mpr hbz.le) hyb_pos.le
              have hz_lt_y : z < y := by
                have hdiff : z - y = u * (x - y) := by
                  dsimp [z]
                  calc u * x + v * y - y = u * x + v * y - (u + v) * y := by rw [huv, one_mul]
                    _ = u * (x - y) := by ring
                have hneg := mul_neg_of_pos_of_neg hu_pos (sub_neg.mpr (hxb_lt.trans hby))
                linarith
              have h1β0 : 0 ≤ 1 - β := by
                dsimp [β]; rw [sub_nonneg, div_le_one hyb_pos]; linarith [hz_lt_y]
              have hz_comb : (1 - β) * b + β * y = z := by
                dsimp [β]; field_simp [hyb_pos.ne']; ring
              have hg_z := hg2.2 ⟨le_rfl, hbc⟩ ⟨hby.le, hy.2⟩ h1β0 hβ0 (sub_add_cancel 1 β)
              simp only [smul_eq_mul, hz_comb] at hg_z
              have hv_sub_β : (v - β) * (y - b) = u * (b - x) := by
                dsimp [β, z]; field_simp [hyb_pos.ne']
                calc v * (y - b) - (u * x + v * y - b)
                    = b * (1 - v) - u * x := by ring
                  _ = b * u - u * x := by rw [← huv]; ring
                  _ = u * (b - x) := by ring
              have hv_ge_β : 0 ≤ v - β :=
                nonneg_of_mul_nonneg_left
                  (by rw [hv_sub_β]; exact (mul_pos hu_pos (sub_pos.mpr hxb_lt)).le) hyb_pos
              have hid : (1 - β) * g b + β * g y = u * g b + (v - β) * g b + β * g y := by
                have : 1 - β = u + (v - β) := by linarith
                rw [this]; ring
              have hlin : (1 - β) * g b + β * g y ≤ u * g x + v * g y := by
                calc (1 - β) * g b + β * g y
                    = u * g b + (v - β) * g b + β * g y := hid
                  _ ≤ u * (g x + s * (b - x)) + (v - β) * (g y - s * (y - b)) + β * g y := by
                      nlinarith [mul_le_mul_of_nonneg_left hgx hu,
                        mul_le_mul_of_nonneg_left hgy hv_ge_β]
                  _ = u * g x + v * g y + s * (u * (b - x) - (v - β) * (y - b)) := by ring
                  _ = u * g x + v * g y := by rw [hv_sub_β, sub_self, mul_zero, add_zero]
              exact hg_z.trans hlin
  · exact hg2.2 ⟨hbx.le, hx.2⟩ ⟨(lt_of_lt_of_le hbx hxy).le, hy.2⟩ hu hv huv

private theorem poly_secant_le_deriv_right {p : Polynomial ℝ} {a b x : ℝ}
    (hconv : ConvexOn ℝ (Icc a b) p.eval) (hax : a ≤ x) (hxb : x < b) :
    (p.eval b - p.eval x) / (b - x) ≤ (Polynomial.derivative p).eval b := by
  obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope (fun u ↦ p.eval u)
    (fun u ↦ (Polynomial.derivative p).eval u) hxb p.continuous.continuousOn
    (fun u _ ↦ p.hasDerivAt u)
  have hmono := (hconv.monotoneOn_deriv (fun u _ ↦ p.differentiableAt))
    ⟨hax.trans hξ.1.le, hξ.2.le⟩ ⟨hax.trans hxb.le, le_rfl⟩ hξ.2.le
  rwa [(p.hasDerivAt ξ).deriv, (p.hasDerivAt b).deriv, hmvt] at hmono

private theorem poly_deriv_left_le_secant {p : Polynomial ℝ} {a b y : ℝ}
    (hconv : ConvexOn ℝ (Icc a b) p.eval) (hay : a < y) (hyb : y ≤ b) :
    (Polynomial.derivative p).eval a ≤ (p.eval y - p.eval a) / (y - a) := by
  obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope (fun u ↦ p.eval u)
    (fun u ↦ (Polynomial.derivative p).eval u) hay p.continuous.continuousOn
    (fun u _ ↦ p.hasDerivAt u)
  have hmono := (hconv.monotoneOn_deriv (fun u _ ↦ p.differentiableAt))
    ⟨le_rfl, hay.le.trans hyb⟩ ⟨hξ.1.le, hξ.2.le.trans hyb⟩ hξ.1.le
  rwa [(p.hasDerivAt a).deriv, (p.hasDerivAt ξ).deriv, hmvt] at hmono

private theorem convexOn_secant_right_of_affine_tail {g : ℝ → ℝ} {a b c s c₀ : ℝ}
    (hab : a ≤ b) (hbc : b < c) (hconv : ConvexOn ℝ (Icc a c) g)
    (haff : EqOn g (fun x ↦ s * x + c₀) (Icc b c)) :
    ∀ x ∈ Ico a c, (g c - g x) / (c - x) ≤ s := by
  intro x hx
  rcases le_or_gt b x with hbx | hxb
  · rw [haff ⟨hbx, hx.2.le⟩, haff ⟨hbc.le, le_rfl⟩]; exact (affine_secant_eq hx.2.ne).le
  · have hsec1 := hconv.secant_mono ⟨hx.1, hx.2.le⟩ ⟨hab, hbc.le⟩
      ⟨hab.trans hbc.le, le_rfl⟩ hxb.ne' hx.2.ne' hbc.le
    rw [haff ⟨le_rfl, hbc.le⟩, haff ⟨hbc.le, le_rfl⟩] at hsec1
    dsimp only at hsec1
    have h1 := (div_le_div_iff₀ (sub_pos.mpr hxb) (sub_pos.mpr hx.2)).mp hsec1
    have hmul : (s * c + c₀ - g x) * (c - b) ≤ (s * (c - x)) * (c - b) := by
      nlinarith [sub_pos.mpr hbc]
    rw [haff ⟨hbc.le, le_rfl⟩]
    exact (div_le_iff₀ (sub_pos.mpr hx.2)).mpr (le_of_mul_le_mul_right hmul (sub_pos.mpr hbc))

private theorem grahamEnvelope_piecewise_convex (p : Polynomial ℝ) (xL xU : ℝ) (h : xL ≤ xU)
    (CI : List ClosedInterval) (S : List (ℕ × ℕ)) (g : ℝ → ℝ)
    (hpw_ci : CI.Pairwise (fun I₁ I₂ ↦ I₁.hi < I₂.lo))
    (hne_ci : CI ≠ [])
    (hhd_ci : (CI.head hne_ci).lo = xL)
    (hlast_ci : (CI.getLast hne_ci).hi = xU)
    (hconv_ci : ∀ I ∈ CI, ConvexOn ℝ I.toSet p.eval)
    (hg_not : ∀ x, (∀ e ∈ S,
        let Ia := CI.getD e.1 fallbackInterval
        let Ib := CI.getD e.2 fallbackInterval
        ¬ (bitanContactLeft p Ia Ib < x ∧ x < bitanContactRight p Ia Ib)) → g x = p.eval x)
    (hg_ex : ∀ x, (∃ e ∈ S,
        let Ia := CI.getD e.1 fallbackInterval
        let Ib := CI.getD e.2 fallbackInterval
        bitanContactLeft p Ia Ib < x ∧ x < bitanContactRight p Ia Ib) →
      ∃ e ∈ S,
        let Ia := CI.getD e.1 fallbackInterval
        let Ib := CI.getD e.2 fallbackInterval
        bitanContactLeft p Ia Ib < x ∧ x < bitanContactRight p Ia Ib ∧
          g x = bitanFn p Ia.lo Ia.hi Ib.lo Ib.hi x)
    (hscan : (CI.length = 1 ∧ S = []) ∨
      (2 ≤ CI.length ∧ S ≠ [] ∧
        (∀ hne : S ≠ [], (S.head hne).1 = 0) ∧
        (∀ hne : S ≠ [], (S.getLast hne).2 = CI.length - 1) ∧
        (∀ e ∈ S, e.1 < e.2 ∧ e.2 ≤ CI.length - 1) ∧
        S.IsChain (fun e₁ e₂ ↦ e₁.2 = e₂.1) ∧
        S.IsChain (fun e₁ e₂ ↦
          bitanSlope p (CI.getD e₁.1 fallbackInterval).lo (CI.getD e₁.1 fallbackInterval).hi
            (CI.getD e₁.2 fallbackInterval).lo (CI.getD e₁.2 fallbackInterval).hi <
          bitanSlope p (CI.getD e₂.1 fallbackInterval).lo (CI.getD e₂.1 fallbackInterval).hi
            (CI.getD e₂.2 fallbackInterval).lo (CI.getD e₂.2 fallbackInterval).hi))) :
    ConvexOn ℝ (Icc xL xU) g ∧
      ∃ (L : List ℝ), L ≠ [] ∧ (∀ hne : L ≠ [], L.head hne = xL) ∧
        (∀ hne : L ≠ [], L.getLast hne = xU) ∧ L.Pairwise (· ≤ ·) ∧
        L.IsChain (fun a b ↦
          (EqOn g p.eval (Icc a b) ∧ ConvexOn ℝ (Icc a b) p.eval) ∨
          (∃ s c : ℝ, EqOn g (fun x ↦ s * x + c) (Icc a b) ∧
            s * a + c = p.eval a ∧ s * b + c = p.eval b)) := by
  rcases hscan with ⟨hci1, hsnil⟩ | ⟨hci2, hsne, hshd, hslast, hsbnds, hschain, hsslopes⟩
  · have hg_eq : g = p.eval := funext fun x ↦ hg_not x (by simp [hsnil])
    have hconv0 : ConvexOn ℝ (CI[0]'(by omega)).toSet p.eval :=
      hconv_ci _ (List.getElem_mem _)
    have hlo0 : (CI[0]'(by omega)).lo = xL := by rw [← hhd_ci, List.head_eq_getElem]
    have hhi0 : (CI[0]'(by omega)).hi = xU := by
      rw [← hlast_ci, List.getLast_eq_getElem]; simp [hci1]
    have hconv_icc : ConvexOn ℝ (Icc xL xU) p.eval := by
      rwa [ClosedInterval.toSet_def, hlo0, hhi0] at hconv0
    refine ⟨hg_eq ▸ hconv_icc, [xL, xU], by simp, fun _ ↦ rfl, fun _ ↦ rfl,
      List.pairwise_pair.mpr h, List.isChain_cons_cons.mpr
        ⟨Or.inl ⟨fun x _ ↦ congrFun hg_eq x, hconv_icc⟩, List.isChain_singleton _⟩⟩
  · set r := S.length
    have hr_pos : 0 < r := List.length_pos_iff.mpr hsne
    have hlo0 : (CI.getD 0 fallbackInterval).lo = xL := by
      rw [getD_eq_getElem CI fallbackInterval (by omega), ← List.head_eq_getElem hne_ci, hhd_ci]
    have hhi_last : (CI.getD (CI.length - 1) fallbackInterval).hi = xU := by
      rw [getD_eq_getElem CI fallbackInterval (by omega), ← List.getLast_eq_getElem hne_ci,
        hlast_ci]
    let xl : ℕ → ℝ := fun t ↦
      let e := S.getD t (0, 0)
      bitanContactLeft p (CI.getD e.1 fallbackInterval) (CI.getD e.2 fallbackInterval)
    let xu : ℕ → ℝ := fun t ↦
      let e := S.getD t (0, 0)
      bitanContactRight p (CI.getD e.1 fallbackInterval) (CI.getD e.2 fallbackInterval)
    let fn : ℕ → ℝ → ℝ := fun t x ↦
      let e := S.getD t (0, 0)
      bitanFn p (CI.getD e.1 fallbackInterval).lo (CI.getD e.1 fallbackInterval).hi
        (CI.getD e.2 fallbackInterval).lo (CI.getD e.2 fallbackInterval).hi x
    let sl : ℕ → ℝ := fun t ↦
      let e := S.getD t (0, 0)
      bitanSlope p (CI.getD e.1 fallbackInterval).lo (CI.getD e.1 fallbackInterval).hi
        (CI.getD e.2 fallbackInterval).lo (CI.getD e.2 fallbackInterval).hi
    let ic : ℕ → ℝ := fun t ↦
      let e := S.getD t (0, 0)
      bitanIntercept p (CI.getD e.1 fallbackInterval).lo (CI.getD e.1 fallbackInterval).hi
        (CI.getD e.2 fallbackInterval).lo (CI.getD e.2 fallbackInterval).hi
    have hfn_eq_sc : ∀ t x, fn t x = sl t * x + ic t := fun _ _ ↦ rfl
    have he_prop : ∀ t (ht : t < r),
        let e := S[t]
        let Ia := CI.getD e.1 fallbackInterval
        let Ib := CI.getD e.2 fallbackInterval
        Ia.hi < Ib.lo ∧
          xl t ∈ Ia.toSet ∧ fn t (xl t) = p.eval (xl t) ∧
          xu t ∈ Ib.toSet ∧ fn t (xu t) = p.eval (xu t) ∧
          xl t < xu t := by
      intro t ht
      obtain ⟨hab, hb_le⟩ := hsbnds S[t] (List.getElem_mem ht)
      have h12 := getD_hi_lt_lo_of_pairwise hpw_ci hab (by omega)
      have hcl := bitanContactLeft_spec p h12
      have hcr := bitanContactRight_spec p h12
      have hxl_eq : xl t = bitanContactLeft p (CI.getD S[t].1 fallbackInterval)
          (CI.getD S[t].2 fallbackInterval) := by dsimp only [xl]; rw [getD_eq_getElem S (0, 0) ht]
      have hxu_eq : xu t = bitanContactRight p (CI.getD S[t].1 fallbackInterval)
          (CI.getD S[t].2 fallbackInterval) := by dsimp only [xu]; rw [getD_eq_getElem S (0, 0) ht]
      have hfn_eq : fn t = fun x ↦ bitanFn p (CI.getD S[t].1 fallbackInterval).lo
          (CI.getD S[t].1 fallbackInterval).hi (CI.getD S[t].2 fallbackInterval).lo
          (CI.getD S[t].2 fallbackInterval).hi x := by
        ext x; dsimp only [fn]; rw [getD_eq_getElem S (0, 0) ht]
      rw [hxl_eq, hxu_eq, hfn_eq]
      exact ⟨h12, hcl.1, hcl.2, hcr.1, hcr.2, hcl.1.2.trans_lt (h12.trans_le hcr.1.1)⟩
    have hadj : ∀ t (ht : t + 1 < r),
        S[t].2 = S[t + 1].1 ∧ sl t < sl (t + 1) ∧ xu t ≤ xl (t + 1) := by
      intro t ht
      have hch := (List.isChain_iff_getElem.mp hschain) t ht
      have hsl := (List.isChain_iff_getElem.mp hsslopes) t ht
      have hsl_eq : sl t < sl (t + 1) := by
        dsimp only [sl]
        rw [getD_eq_getElem S (0, 0) (Nat.lt_of_succ_lt ht), getD_eq_getElem S (0, 0) ht]
        exact hsl
      obtain ⟨h12, hcl1, hcl2, hcr1, hcr2, _⟩ := he_prop t (Nat.lt_of_succ_lt ht)
      obtain ⟨h23, hcl1', hcl2', hcr1', hcr2', _⟩ := he_prop (t + 1) ht
      dsimp only [fn] at hcl2 hcr2 hcl2' hcr2'
      rw [getD_eq_getElem S (0, 0) (Nat.lt_of_succ_lt ht)] at hcl2 hcr2
      rw [getD_eq_getElem S (0, 0) ht] at hcl2' hcr2'
      rw [← hch] at h23 hcl1' hcl2' hcr2' hsl
      have hord := (bitan_contact_order_and_deriv p h12 h23 hsl
        hcl1 hcl2 hcr1 hcr2 hcl1' hcl2' hcr1' hcr2').1
      exact ⟨hch, hsl_eq, hord⟩
    have hchain_le : ∀ a b, a ≤ b → b < r → xu a ≤ xl b ∨ a = b := by
      intro a b hab hb
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact Or.inr rfl
      · left
        induction b with
        | zero => omega
        | succ b ih =>
            rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hab'
            · exact (hadj a hb).2.2
            · exact (ih hab'.le (Nat.lt_of_succ_lt hb) hab').trans
                ((he_prop b (Nat.lt_of_succ_lt hb)).2.2.2.2.2.le.trans (hadj b hb).2.2)
    have hxl_le_xu : ∀ a b, a ≤ b → b < r → xl a ≤ xu b := by
      intro a b hab hb
      rcases hchain_le a b hab hb with hle | rfl
      · exact (he_prop a (hab.trans_lt hb)).2.2.2.2.2.le.trans
          (hle.trans (he_prop b hb).2.2.2.2.2.le)
      · exact (he_prop a hb).2.2.2.2.2.le
    have hxL_le_xl0 : xL ≤ xl 0 := by
      have h0_eq : S[0].1 = 0 := by simpa [List.head_eq_getElem] using hshd hsne
      have hlo := (he_prop 0 hr_pos).2.1.1
      rw [h0_eq, hlo0] at hlo
      exact hlo
    have hxu_last_le_xU : xu (r - 1) ≤ xU := by
      have hlast_eq : S[r - 1].2 = CI.length - 1 := by
        simpa [r, List.getLast_eq_getElem] using hslast hsne
      have hhi := (he_prop (r - 1) (Nat.sub_lt hr_pos zero_lt_one)).2.2.2.1.2
      rw [hlast_eq, hhi_last] at hhi
      exact hhi
    have hno_open_contact : ∀ t (ht : t < r) k (hk : k < r),
        ¬ (xl k < xl t ∧ xl t < xu k) ∧ ¬ (xl k < xu t ∧ xu t < xu k) := by
      intro t ht k hk
      refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
      · rcases lt_trichotomy k t with hkt | rfl | htk
        · rcases hchain_le k t hkt.le ht with hle | heq
          · linarith [hle, hmem.2]
          · omega
        · linarith [hmem.1]
        · rcases hchain_le t k htk.le hk with hle | heq
          · linarith [hle, (he_prop t ht).2.2.2.2.2, hmem.1]
          · omega
      · rcases lt_trichotomy k t with hkt | rfl | htk
        · rcases hchain_le k t hkt.le ht with hle | heq
          · linarith [hle, (he_prop t ht).2.2.2.2.2, hmem.2]
          · omega
        · linarith [hmem.2]
        · rcases hchain_le t k htk.le hk with hle | heq
          · linarith [hle, hmem.1]
          · omega
    have hg_outside : ∀ x, (∀ t (ht : t < r), ¬ (xl t < x ∧ x < xu t)) → g x = p.eval x := by
      intro x hnot
      refine hg_not x fun e he_mem hpred ↦ ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he_mem
      have hxlk : bitanContactLeft p (CI.getD S[k].1 fallbackInterval)
          (CI.getD S[k].2 fallbackInterval) = xl k := by
        dsimp only [xl]; rw [getD_eq_getElem S (0, 0) hk]
      have hxuk : bitanContactRight p (CI.getD S[k].1 fallbackInterval)
          (CI.getD S[k].2 fallbackInterval) = xu k := by
        dsimp only [xu]; rw [getD_eq_getElem S (0, 0) hk]
      rw [hxlk, hxuk] at hpred; exact hnot k hk hpred
    have hg_on_B : ∀ t (ht : t < r), EqOn g (fn t) (Icc (xl t) (xu t)) := by
      intro t ht x hx
      rcases eq_or_lt_of_le hx.1 with rfl | hxl_lt
      · obtain ⟨_, _, hcl2, _, _, _⟩ := he_prop t ht
        rw [hcl2, hg_outside (xl t) fun k hk ↦ (hno_open_contact t ht k hk).1]
      · rcases eq_or_lt_of_le hx.2 with rfl | hxu_lt
        · obtain ⟨_, _, _, _, hcr2, _⟩ := he_prop t ht
          rw [hcr2, hg_outside (xu t) fun k hk ↦ (hno_open_contact t ht k hk).2]
        · have hex : ∃ e ∈ S,
              let Ia := CI.getD e.1 fallbackInterval
              let Ib := CI.getD e.2 fallbackInterval
              bitanContactLeft p Ia Ib < x ∧ x < bitanContactRight p Ia Ib := by
            refine ⟨S[t], List.getElem_mem ht, ?_⟩
            have hxl_eq : bitanContactLeft p (CI.getD S[t].1 fallbackInterval)
                (CI.getD S[t].2 fallbackInterval) = xl t := by
              dsimp only [xl]; rw [getD_eq_getElem S (0, 0) ht]
            have hxu_eq : bitanContactRight p (CI.getD S[t].1 fallbackInterval)
                (CI.getD S[t].2 fallbackInterval) = xu t := by
              dsimp only [xu]; rw [getD_eq_getElem S (0, 0) ht]
            dsimp only; rw [hxl_eq, hxu_eq]; exact ⟨hxl_lt, hxu_lt⟩
          obtain ⟨e, he_mem, hlt1, hlt2, heq_g⟩ := hg_ex x hex
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he_mem
          have hxlk : bitanContactLeft p (CI.getD S[k].1 fallbackInterval)
              (CI.getD S[k].2 fallbackInterval) = xl k := by
            dsimp only [xl]; rw [getD_eq_getElem S (0, 0) hk]
          have hxuk : bitanContactRight p (CI.getD S[k].1 fallbackInterval)
              (CI.getD S[k].2 fallbackInterval) = xu k := by
            dsimp only [xu]; rw [getD_eq_getElem S (0, 0) hk]
          rw [hxlk] at hlt1; rw [hxuk] at hlt2
          have hkt_eq : k = t := by
            by_contra hne_kt
            rcases lt_or_gt_of_ne hne_kt with hkt | htk
            · rcases hchain_le k t hkt.le ht with hle | heq
              · linarith [hle, hlt2, hxl_lt]
              · omega
            · rcases hchain_le t k htk.le hk with hle | heq
              · linarith [hle, hlt1, hxu_lt]
              · omega
          subst hkt_eq; rw [heq_g]; dsimp only [fn]; rw [getD_eq_getElem S (0, 0) hk]
    have hC0 : EqOn g p.eval (Icc xL (xl 0)) ∧ ConvexOn ℝ (Icc xL (xl 0)) p.eval := by
      refine ⟨fun x hx ↦ hg_outside x fun k hk hmem ↦ ?_, ?_⟩
      · rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · linarith [hx.2, hmem.1]
        · rcases hchain_le 0 k (Nat.zero_le k) hk with hle | heq
          · linarith [hx.2, (he_prop 0 hr_pos).2.2.2.2.2, hle, hmem.1]
          · omega
      · have h0_eq : S[0].1 = 0 := by simpa [List.head_eq_getElem] using hshd hsne
        obtain ⟨_, hcl1, _, _, _, _⟩ := he_prop 0 hr_pos
        rw [h0_eq] at hcl1
        have hI0 : CI.getD 0 fallbackInterval ∈ CI := by
          rw [getD_eq_getElem CI fallbackInterval (by omega)]; exact List.getElem_mem _
        exact (hconv_ci _ hI0).subset
          (fun x hx ↦ ⟨hlo0 ▸ hx.1, hx.2.trans hcl1.2⟩) (convex_Icc xL (xl 0))
    have hCmid : ∀ t (ht : t + 1 < r),
        EqOn g p.eval (Icc (xu t) (xl (t + 1))) ∧ ConvexOn ℝ (Icc (xu t) (xl (t + 1))) p.eval := by
      intro t ht
      refine ⟨fun x hx ↦ hg_outside x fun k hk hmem ↦ ?_, ?_⟩
      · rcases le_or_gt k t with hkt | htk
        · rcases hchain_le k t hkt (Nat.lt_of_succ_lt ht) with hle | rfl
          · linarith [hle, (he_prop t (Nat.lt_of_succ_lt ht)).2.2.2.2.2, hx.1, hmem.2]
          · linarith [hx.1, hmem.2]
        · rcases hchain_le (t + 1) k (Nat.succ_le_of_lt htk) hk with hle | rfl
          · linarith [hx.2, (he_prop (t + 1) ht).2.2.2.2.2, hle, hmem.1]
          · linarith [hx.2, hmem.1]
      · obtain ⟨_, _, _, hcr1, _, _⟩ := he_prop t (Nat.lt_of_succ_lt ht)
        obtain ⟨_, hcl1', _, _, _, _⟩ := he_prop (t + 1) ht
        rw [← (hadj t ht).1] at hcl1'
        have hb_le : S[t].2 ≤ CI.length - 1 := (hsbnds S[t] (List.getElem_mem _)).2
        have hIb : CI.getD S[t].2 fallbackInterval ∈ CI := by
          rw [getD_eq_getElem CI fallbackInterval (by omega)]; exact List.getElem_mem _
        exact (hconv_ci _ hIb).subset
          (fun x hx ↦ ⟨hcr1.1.trans hx.1, hx.2.trans hcl1'.2⟩) (convex_Icc (xu t) (xl (t + 1)))
    have hClast : EqOn g p.eval (Icc (xu (r - 1)) xU) ∧
        ConvexOn ℝ (Icc (xu (r - 1)) xU) p.eval := by
      refine ⟨fun x hx ↦ hg_outside x fun k hk hmem ↦ ?_, ?_⟩
      · rcases hchain_le k (r - 1) (Nat.le_sub_one_of_lt hk) (Nat.sub_lt hr_pos zero_lt_one) with
          hle | rfl
        · linarith [hle, (he_prop (r - 1) (Nat.sub_lt hr_pos zero_lt_one)).2.2.2.2.2, hx.1, hmem.2]
        · linarith [hx.1, hmem.2]
      · have hlast_eq : S[r - 1].2 = CI.length - 1 := by
          simpa [r, List.getLast_eq_getElem] using hslast hsne
        obtain ⟨_, _, _, hcr1, _, _⟩ := he_prop (r - 1) (Nat.sub_lt hr_pos zero_lt_one)
        rw [hlast_eq] at hcr1
        have hIk : CI.getD (CI.length - 1) fallbackInterval ∈ CI := by
          rw [getD_eq_getElem CI fallbackInterval (by omega)]; exact List.getElem_mem _
        exact (hconv_ci _ hIk).subset
          (fun x hx ↦ ⟨hcr1.1.trans hx.1, hhi_last ▸ hx.2⟩) (convex_Icc (xu (r - 1)) xU)
    have hB_conv : ∀ t (ht : t < r), ConvexOn ℝ (Icc (xl t) (xu t)) g := by
      intro t ht
      refine ConvexOn.congr ?_ (hg_on_B t ht).symm
      refine ⟨convex_Icc (xl t) (xu t), fun x _ y _ u v _ _ huv ↦ ?_⟩
      simp only [hfn_eq_sc]
      calc sl t * (u * x + v * y) + ic t = sl t * (u * x + v * y) + (u + v) * ic t := by
            rw [huv, one_mul]
        _ = u * (sl t * x + ic t) + v * (sl t * y + ic t) := by ring
        _ ≤ _ := le_rfl
    have hderiv_l_le : ∀ t (ht : t < r), (CI.getD S[t].1 fallbackInterval).lo < xl t →
        (Polynomial.derivative p).eval (xl t) ≤ sl t := by
      intro t ht hlt
      obtain ⟨h12, hcl1, hcl2, _, _, _⟩ := he_prop t ht
      have hsc_eq : sl t = bitanSlope p (CI.getD S[t].1 fallbackInterval).lo
          (CI.getD S[t].1 fallbackInterval).hi (CI.getD S[t].2 fallbackInterval).lo
          (CI.getD S[t].2 fallbackInterval).hi := by
        dsimp only [sl]; rw [getD_eq_getElem S (0, 0) ht]
      have hic_eq : ic t = bitanIntercept p (CI.getD S[t].1 fallbackInterval).lo
          (CI.getD S[t].1 fallbackInterval).hi (CI.getD S[t].2 fallbackInterval).lo
          (CI.getD S[t].2 fallbackInterval).hi := by
        dsimp only [ic]; rw [getD_eq_getElem S (0, 0) ht]
      rw [hsc_eq]; exact bitangent_left_deriv_le (isBitangent_bitanFn p
        (CI.getD S[t].1 fallbackInterval).le (CI.getD S[t].2 fallbackInterval).le h12)
        hcl1 (by rw [← hsc_eq, ← hic_eq]; exact hcl2) hlt
    have hderiv_r_ge : ∀ t (ht : t < r), xu t < (CI.getD S[t].2 fallbackInterval).hi →
        sl t ≤ (Polynomial.derivative p).eval (xu t) := by
      intro t ht hlt
      obtain ⟨h12, _, _, hcr1, hcr2, _⟩ := he_prop t ht
      have hsc_eq : sl t = bitanSlope p (CI.getD S[t].1 fallbackInterval).lo
          (CI.getD S[t].1 fallbackInterval).hi (CI.getD S[t].2 fallbackInterval).lo
          (CI.getD S[t].2 fallbackInterval).hi := by
        dsimp only [sl]; rw [getD_eq_getElem S (0, 0) ht]
      have hic_eq : ic t = bitanIntercept p (CI.getD S[t].1 fallbackInterval).lo
          (CI.getD S[t].1 fallbackInterval).hi (CI.getD S[t].2 fallbackInterval).lo
          (CI.getD S[t].2 fallbackInterval).hi := by
        dsimp only [ic]; rw [getD_eq_getElem S (0, 0) ht]
      rw [hsc_eq]; exact bitangent_right_deriv_ge (isBitangent_bitanFn p
        (CI.getD S[t].1 fallbackInterval).le (CI.getD S[t].2 fallbackInterval).le h12)
        hcr1 (by rw [← hsc_eq, ← hic_eq]; exact hcr2) hlt
    have hprefix : ∀ t (ht : t < r),
        ConvexOn ℝ (Icc xL (xu t)) g ∧
          ∀ x ∈ Ico xL (xu t), (g (xu t) - g x) / (xu t - x) ≤ sl t := by
      intro t
      induction t with
      | zero =>
          intro ht
          have hC0_g : ConvexOn ℝ (Icc xL (xl 0)) g := hC0.2.congr hC0.1.symm
          have hconv0 : ConvexOn ℝ (Icc xL (xu 0)) g := by
            refine convexOn_Icc_union_of_secant_le hxL_le_xl0 (he_prop 0 ht).2.2.2.2.2.le
              hC0_g (hB_conv 0 ht) fun hlt1 _ ↦ ⟨sl 0, ?_, ?_⟩
            · intro x hx
              have h0_eq : S[0].1 = 0 := by simpa [List.head_eq_getElem] using hshd hsne
              rw [hC0.1 ⟨hxL_le_xl0, le_rfl⟩, hC0.1 ⟨hx.1, hx.2.le⟩]
              exact (poly_secant_le_deriv_right hC0.2 hx.1 hx.2).trans
                (hderiv_l_le 0 ht (by rw [h0_eq, hlo0]; exact hlt1))
            · intro y hy
              rw [hg_on_B 0 ht ⟨hy.1.le, hy.2⟩,
                hg_on_B 0 ht ⟨le_rfl, (he_prop 0 ht).2.2.2.2.2.le⟩]
              simp only [hfn_eq_sc]; exact (affine_secant_eq hy.1.ne).ge
          exact ⟨hconv0, convexOn_secant_right_of_affine_tail hxL_le_xl0
            (he_prop 0 ht).2.2.2.2.2 hconv0 (hg_on_B 0 ht)⟩
      | succ t ih =>
          intro ht1
          have ht : t < r := Nat.lt_of_succ_lt ht1
          obtain ⟨hprev_conv, hprev_sec⟩ := ih ht
          have hxu_le_xl : xu t ≤ xl (t + 1) := (hadj t ht1).2.2
          have hxL_le_xut : xL ≤ xu t := hxL_le_xl0.trans (hxl_le_xu 0 t (Nat.zero_le t) ht)
          have hmid_conv : ConvexOn ℝ (Icc xL (xl (t + 1))) g := by
            have hC_g : ConvexOn ℝ (Icc (xu t) (xl (t + 1))) g :=
              (hCmid t ht1).2.congr (hCmid t ht1).1.symm
            refine convexOn_Icc_union_of_secant_le hxL_le_xut hxu_le_xl hprev_conv hC_g
              fun _ hlt2 ↦ ⟨sl t, hprev_sec, fun y hy ↦ ?_⟩
            obtain ⟨_, hcl1', _, _, _, _⟩ := he_prop (t + 1) ht1
            rw [← (hadj t ht1).1] at hcl1'
            rw [(hCmid t ht1).1 ⟨hy.1.le, hy.2⟩, (hCmid t ht1).1 ⟨le_rfl, hxu_le_xl⟩]
            exact (hderiv_r_ge t ht (hlt2.trans_le hcl1'.2)).trans
              (poly_deriv_left_le_secant (hCmid t ht1).2 hy.1 hy.2)
          have hleft_sl1 : ∀ x ∈ Ico xL (xl (t + 1)),
              (g (xl (t + 1)) - g x) / (xl (t + 1) - x) ≤ sl (t + 1) := by
            rcases eq_or_lt_of_le hxu_le_xl with heq | hlt_gap
            · intro x hx
              rw [← heq] at hx ⊢
              exact (hprev_sec x hx).trans (hadj t ht1).2.1.le
            · obtain ⟨_, _, _, hcr1, _, _⟩ := he_prop t ht
              have hch := (hadj t ht1).1
              have hder_eq := hderiv_l_le (t + 1) ht1 (by rw [← hch]; exact hcr1.1.trans_lt hlt_gap)
              have hgap_bound : ∀ z ∈ Ioo (xu t) (xl (t + 1)),
                  (g (xl (t + 1)) - g z) / (xl (t + 1) - z) ≤ sl (t + 1) := by
                intro z hz
                rw [(hCmid t ht1).1 ⟨hlt_gap.le, le_rfl⟩, (hCmid t ht1).1 ⟨hz.1.le, hz.2.le⟩]
                exact (poly_secant_le_deriv_right (hCmid t ht1).2 hz.1.le hz.2).trans hder_eq
              have hsec2 : (g (xl (t + 1)) - g (xu t)) / (xl (t + 1) - xu t) ≤ sl (t + 1) := by
                rw [(hCmid t ht1).1 ⟨hlt_gap.le, le_rfl⟩, (hCmid t ht1).1 ⟨le_rfl, hlt_gap.le⟩]
                exact (poly_secant_le_deriv_right (hCmid t ht1).2 le_rfl hlt_gap).trans hder_eq
              intro x hx
              rcases le_or_gt (xu t) x with hxut_le | hx_lt_xut
              · rcases eq_or_lt_of_le hxut_le with rfl | hxut_lt
                · exact hsec2
                · exact hgap_bound x ⟨hxut_lt, hx.2⟩
              · have hsec1 := hmid_conv.secant_mono ⟨hx.1, hx.2.le⟩ ⟨hxL_le_xut, hlt_gap.le⟩
                  ⟨hxL_le_xut.trans hlt_gap.le, le_rfl⟩ hx_lt_xut.ne' hx.2.ne' hlt_gap.le
                have h1 := (div_le_div_iff₀ (sub_pos.mpr hx_lt_xut) (sub_pos.mpr hx.2)).mp hsec1
                have h2 := (div_le_iff₀ (sub_pos.mpr hlt_gap)).mp hsec2
                have hmul : (g (xl (t + 1)) - g x) * (xl (t + 1) - xu t) ≤
                    (sl (t + 1) * (xl (t + 1) - x)) * (xl (t + 1) - xu t) := by
                  nlinarith [sub_pos.mpr hx.2]
                exact (div_le_iff₀ (sub_pos.mpr hx.2)).mpr
                  (le_of_mul_le_mul_right hmul (sub_pos.mpr hlt_gap))
          have hconv_next : ConvexOn ℝ (Icc xL (xu (t + 1))) g := by
            refine convexOn_Icc_union_of_secant_le (hxL_le_xut.trans hxu_le_xl)
              (he_prop (t + 1) ht1).2.2.2.2.2.le hmid_conv (hB_conv (t + 1) ht1)
              fun _ _ ↦ ⟨sl (t + 1), hleft_sl1, fun y hy ↦ ?_⟩
            rw [hg_on_B (t + 1) ht1 ⟨hy.1.le, hy.2⟩,
              hg_on_B (t + 1) ht1 ⟨le_rfl, (he_prop (t + 1) ht1).2.2.2.2.2.le⟩]
            simp only [hfn_eq_sc]; exact (affine_secant_eq hy.1.ne).ge
          exact ⟨hconv_next, convexOn_secant_right_of_affine_tail (hxL_le_xut.trans hxu_le_xl)
            (he_prop (t + 1) ht1).2.2.2.2.2 hconv_next (hg_on_B (t + 1) ht1)⟩
    have hr1 : r - 1 < r := Nat.sub_lt hr_pos zero_lt_one
    obtain ⟨hpref_conv, hpref_sec⟩ := hprefix (r - 1) hr1
    have hxL_le_xur : xL ≤ xu (r - 1) := hxL_le_xl0.trans (hxl_le_xu 0 (r - 1) (Nat.zero_le _) hr1)
    have hfull_conv : ConvexOn ℝ (Icc xL xU) g := by
      have hC_g : ConvexOn ℝ (Icc (xu (r - 1)) xU) g := hClast.2.congr hClast.1.symm
      refine convexOn_Icc_union_of_secant_le hxL_le_xur hxu_last_le_xU hpref_conv hC_g
        fun _ hlt2 ↦ ⟨sl (r - 1), hpref_sec, fun y hy ↦ ?_⟩
      have hlast_eq : S[r - 1].2 = CI.length - 1 := by
        simpa [r, List.getLast_eq_getElem] using hslast hsne
      rw [hClast.1 ⟨hy.1.le, hy.2⟩, hClast.1 ⟨le_rfl, hxu_last_le_xU⟩]
      exact (hderiv_r_ge (r - 1) hr1 (by rw [hlast_eq, hhi_last]; exact hlt2)).trans
        (poly_deriv_left_le_secant hClast.2 hy.1 hy.2)
    let midPts : ℕ → List ℝ := Nat.rec [] (fun m acc ↦ acc ++ [xl m, xu m])
    have hmid_spec : ∀ m (hm : m ≤ r),
        (∀ z ∈ midPts m, xL ≤ z ∧ z ≤ xU) ∧
        (midPts m).Pairwise (· ≤ ·) ∧
        (∀ hne : midPts m ≠ [], (midPts m).head hne = xl 0) ∧
        (∀ hne : midPts m ≠ [], (midPts m).getLast hne = xu (m - 1)) ∧
        (midPts m).IsChain (fun a b ↦
          (EqOn g p.eval (Icc a b) ∧ ConvexOn ℝ (Icc a b) p.eval) ∨
          (∃ s c : ℝ, EqOn g (fun x ↦ s * x + c) (Icc a b) ∧
            s * a + c = p.eval a ∧ s * b + c = p.eval b)) := by
      intro m
      induction m with
      | zero => intro _; simp [midPts]
      | succ m ih =>
          intro hm1
          have hm : m < r := Nat.lt_of_succ_le hm1
          obtain ⟨hbnd, hpw_m, hhd_m, hlast_m, hch_m⟩ := ih hm.le
          have hB_item : ∃ s c : ℝ, EqOn g (fun x ↦ s * x + c) (Icc (xl m) (xu m)) ∧
              s * xl m + c = p.eval (xl m) ∧ s * xu m + c = p.eval (xu m) :=
            ⟨sl m, ic m, hg_on_B m hm, (he_prop m hm).2.2.1, (he_prop m hm).2.2.2.2.1⟩
          have hxu_le_xur : xu m ≤ xu (r - 1) := by
            rcases hchain_le m (r - 1) (Nat.le_sub_one_of_lt hm) hr1 with hle | heq
            · exact hle.trans (he_prop (r - 1) hr1).2.2.2.2.2.le
            · rw [heq]
          have hxm_bnds : xL ≤ xl m ∧ xu m ≤ xU :=
            ⟨hxL_le_xl0.trans (by
                rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
                · exact le_rfl
                · exact (he_prop 0 hr_pos).2.2.2.2.2.le.trans
                    ((hchain_le 0 m hm_pos.le hm).resolve_right (by omega))),
              hxu_le_xur.trans hxu_last_le_xU⟩
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro z hz
            simp only [midPts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with hz | rfl | rfl
            · exact hbnd z hz
            · exact ⟨hxm_bnds.1, (he_prop m hm).2.2.2.2.2.le.trans hxm_bnds.2⟩
            · exact ⟨hxm_bnds.1.trans (he_prop m hm).2.2.2.2.2.le, hxm_bnds.2⟩
          · dsimp only [midPts]
            rw [List.pairwise_append]
            refine ⟨hpw_m, List.pairwise_pair.mpr (he_prop m hm).2.2.2.2.2.le, ?_⟩
            intro z hz w hw
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            have hne_m : midPts m ≠ [] := fun hnil ↦ by
              dsimp only [midPts] at hnil; rw [hnil] at hz; simp at hz
            have hz_le : z ≤ xu (m - 1) := by
              obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hz
              change idx < (midPts m).length at hidx
              rw [← hlast_m hne_m, List.getLast_eq_getElem]
              rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hidx) with rfl | hlt_i
              · exact le_rfl
              · exact (List.pairwise_iff_getElem.mp hpw_m) idx ((midPts m).length - 1)
                  hidx (by omega) hlt_i
            have hm_pos : 0 < m := by
              cases m with | zero => simp [midPts] at hne_m | succ _ => exact Nat.succ_pos _
            have hxu_le_xlm : xu (m - 1) ≤ xl m := by
              simpa [Nat.sub_add_cancel hm_pos] using (hadj (m - 1) (by omega)).2.2
            rcases hw with rfl | rfl
            · exact hz_le.trans hxu_le_xlm
            · exact hz_le.trans (hxu_le_xlm.trans (he_prop m hm).2.2.2.2.2.le)
          · intro _
            cases m with
            | zero => simp [midPts]
            | succ k =>
                have hne_m : midPts (k + 1) ≠ [] := fun hnil ↦ by
                  have hlen := congrArg List.length hnil; simp [midPts] at hlen
                dsimp only [midPts]
                rw [List.head_append_of_ne_nil hne_m, hhd_m hne_m]
          · intro _; dsimp only [midPts]; simp
          · dsimp only [midPts]
            rw [List.isChain_append]
            refine ⟨hch_m,
              List.isChain_cons_cons.mpr ⟨Or.inr hB_item, List.isChain_singleton _⟩, ?_⟩
            intro u hu v hv
            rw [Option.mem_def, List.getLast?_eq_some_iff] at hu
            obtain ⟨w', hw'⟩ := hu
            have hne_m : midPts m ≠ [] := fun hnil ↦ by
              dsimp only [midPts] at hnil; rw [hnil] at hw'; simp at hw'
            have hw'' : midPts m = w' ++ [u] := hw'
            have hu_eq : u = (midPts m).getLast hne_m := by simp [hw'']
            simp only [Option.mem_def, List.head?_cons, Option.some.injEq] at hv; subst hv
            have hm_pos : 0 < m := by
              cases m with | zero => simp [midPts] at hne_m | succ _ => exact Nat.succ_pos _
            rw [hu_eq, hlast_m hne_m]; left
            simpa [Nat.sub_add_cancel hm_pos] using hCmid (m - 1) (by omega)
    obtain ⟨hbnd_r, hpw_r, hhd_r, hlast_r, hch_r⟩ := hmid_spec r le_rfl
    have hne_r : midPts r ≠ [] := fun hnil ↦ by
      have hlen := congrArg List.length hnil
      cases hr : S.length with
      | zero => omega
      | succ k => simp [midPts, r, hr] at hlen
    refine ⟨hfull_conv, xL :: (midPts r ++ [xU]), by simp, fun _ ↦ rfl, fun _ ↦ by simp, ?_, ?_⟩
    · rw [List.pairwise_cons, List.pairwise_append]
      refine ⟨fun z hz ↦ ?_, ⟨hpw_r, List.pairwise_singleton _ _, fun z hz w hw ↦ ?_⟩⟩
      · simp only [List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact (hbnd_r z hz).1
        · exact h
      · rw [List.mem_singleton] at hw; subst hw; exact (hbnd_r z hz).2
    · rw [List.isChain_cons]
      refine ⟨?_, ?_⟩
      · intro z hz
        rw [Option.mem_def, List.head?_eq_some_iff] at hz
        obtain ⟨tl', hcons⟩ := hz
        have hz_eq : z = (midPts r ++ [xU]).head (by simp [hne_r]) := by simp [hcons]
        rw [hz_eq, List.head_append_of_ne_nil hne_r, hhd_r hne_r]; exact Or.inl hC0
      · rw [List.isChain_append]
        refine ⟨hch_r, List.isChain_singleton _, ?_⟩
        intro u hu v hv
        rw [Option.mem_def, List.getLast?_eq_some_iff] at hu
        obtain ⟨w', hw'⟩ := hu
        have hu_eq : u = (midPts r).getLast hne_r := by simp [hw']
        simp only [Option.mem_def, List.head?_cons, Option.some.injEq] at hv; subst hv
        rw [hu_eq, hlast_r hne_r]; exact Or.inl hClast

private theorem convexOn_grahamEnvelope_aux (p : Polynomial ℝ) (xL xU : ℝ) (h : xL ≤ xU) :
    ConvexOn ℝ (Icc xL xU) (grahamEnvelope p xL xU h) ∧
      ∃ (L : List ℝ), L ≠ [] ∧ (∀ hne : L ≠ [], L.head hne = xL) ∧
        (∀ hne : L ≠ [], L.getLast hne = xU) ∧ L.Pairwise (· ≤ ·) ∧
        L.IsChain (fun a b ↦
          (EqOn (grahamEnvelope p xL xU h) p.eval (Icc a b) ∧ ConvexOn ℝ (Icc a b) p.eval) ∨
          (∃ s c : ℝ, EqOn (grahamEnvelope p xL xU h) (fun x ↦ s * x + c) (Icc a b) ∧
            s * a + c = p.eval a ∧ s * b + c = p.eval b)) := by
  have hscan := continuousGrahamScan_inv p xL xU h
  dsimp only at hscan
  refine grahamEnvelope_piecewise_convex p xL xU h
    (convexIntervals p xL xU h) (continuousGrahamScan p xL xU h) (grahamEnvelope p xL xU h)
    (convexIntervals_pairwise_lt p xL xU h) (convexIntervals_nonempty p xL xU h)
    (convexIntervals_head_lo p xL xU h) (convexIntervals_last_hi p xL xU h)
    (fun _ hI ↦ convexOn_of_mem_convexIntervals p xL xU h hI)
    (grahamEnvelope_eq_of_not_mem_open p xL xU h)
    (grahamEnvelope_eq_of_exists_mem_open p xL xU h) ?_
  rcases hscan with h1 | ⟨h2, hne, hhd, hlast, hbnds, hchain, _, hslopes⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h2, hne, hhd, hlast, hbnds, hchain, hslopes⟩

/-- Theorem `\label{thm:graham}` (convexity): `grahamEnvelope` is convex on `[xL, xU]`. -/
theorem convexOn_grahamEnvelope (p : Polynomial ℝ) (xL xU : ℝ) (h : xL ≤ xU) :
    ConvexOn ℝ (Icc xL xU) (grahamEnvelope p xL xU h) :=
  (convexOn_grahamEnvelope_aux p xL xU h).1

/-- Theorem `\label{thm:graham}` (exactness): `grahamEnvelope` is the convex envelope of
`p.eval` over `[xL, xU]`. -/
theorem isConvexEnvelope_grahamEnvelope (p : Polynomial ℝ) (xL xU : ℝ) (h : xL ≤ xU) :
    IsConvexEnvelope (Icc xL xU) p.eval (grahamEnvelope p xL xU h) := by
  change Convex.IsConvexEnvelopeOn (Icc xL xU) p.eval (grahamEnvelope p xL xU h)
  rw [Convex.isConvexEnvelopeOn_iff]
  refine ⟨⟨convexOn_grahamEnvelope p xL xU h, grahamEnvelope_le p xL xU h⟩, ?_⟩
  intro g' hg'_conv hg'_le x hx
  by_cases hex : ∃ e ∈ continuousGrahamScan p xL xU h,
      let CI := convexIntervals p xL xU h
      let Ia := CI.getD e.1 fallbackInterval
      let Ib := CI.getD e.2 fallbackInterval
      bitanContactLeft p Ia Ib < x ∧ x < bitanContactRight p Ia Ib
  · obtain ⟨e, he_mem, hlt1, hlt2, heq⟩ := grahamEnvelope_eq_of_exists_mem_open p xL xU h x hex
    rw [heq]
    set CI := convexIntervals p xL xU h
    rcases continuousGrahamScan_inv p xL xU h with ⟨_, hnil⟩ | ⟨_, _, _, _, hbnds, _, _, _⟩
    · rw [hnil] at he_mem; simp at he_mem
    · obtain ⟨hab, hb_le⟩ := hbnds e he_mem
      have h12 : (CI.getD e.1 fallbackInterval).hi < (CI.getD e.2 fallbackInterval).lo :=
        getD_hi_lt_lo_of_pairwise (convexIntervals_pairwise_lt p xL xU h) hab (by omega)
      set Ia := CI.getD e.1 fallbackInterval
      set Ib := CI.getD e.2 fallbackInterval
      set a := bitanContactLeft p Ia Ib
      set b := bitanContactRight p Ia Ib
      have hsub := convexIntervals_subset_Icc p xL xU h
      have hIa_mem : Ia ∈ CI := by
        dsimp only [Ia]
        rw [getD_eq_getElem CI fallbackInterval (by dsimp only [CI]; omega)]
        exact List.getElem_mem _
      have hIb_mem : Ib ∈ CI := by
        dsimp only [Ib]
        rw [getD_eq_getElem CI fallbackInterval (by dsimp only [CI]; omega)]
        exact List.getElem_mem _
      have ha_icc : a ∈ Icc xL xU := hsub Ia hIa_mem (bitanContactLeft_spec p h12).1
      have hb_icc : b ∈ Icc xL xU := hsub Ib hIb_mem (bitanContactRight_spec p h12).1
      have hba_pos : 0 < b - a := sub_pos.mpr (hlt1.trans hlt2)
      set u := (b - x) / (b - a)
      set v := (x - a) / (b - a)
      have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hlt2.le) hba_pos.le
      have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hlt1.le) hba_pos.le
      have huv : u + v = 1 := by
        dsimp [u, v]; rw [← add_div, sub_add_sub_cancel, div_self hba_pos.ne']
      have hcomb : u * a + v * b = x := by
        dsimp [u, v]; field_simp [hba_pos.ne']; ring
      have haff : bitanFn p Ia.lo Ia.hi Ib.lo Ib.hi x =
          u * bitanFn p Ia.lo Ia.hi Ib.lo Ib.hi a +
            v * bitanFn p Ia.lo Ia.hi Ib.lo Ib.hi b := by
        simp only [bitanFn_apply]
        calc bitanSlope p Ia.lo Ia.hi Ib.lo Ib.hi * x +
                bitanIntercept p Ia.lo Ia.hi Ib.lo Ib.hi
            = bitanSlope p Ia.lo Ia.hi Ib.lo Ib.hi * (u * a + v * b) +
                (u + v) * bitanIntercept p Ia.lo Ia.hi Ib.lo Ib.hi := by rw [hcomb, huv, one_mul]
          _ = u * (bitanSlope p Ia.lo Ia.hi Ib.lo Ib.hi * a +
                bitanIntercept p Ia.lo Ia.hi Ib.lo Ib.hi) +
              v * (bitanSlope p Ia.lo Ia.hi Ib.lo Ib.hi * b +
                bitanIntercept p Ia.lo Ia.hi Ib.lo Ib.hi) := by ring
      have hg_conv_pt := hg'_conv.2 ha_icc hb_icc hu hv huv
      simp only [smul_eq_mul, hcomb] at hg_conv_pt
      calc g' x ≤ u * g' a + v * g' b := hg_conv_pt
        _ ≤ u * p.eval a + v * p.eval b :=
            add_le_add (mul_le_mul_of_nonneg_left (hg'_le a ha_icc) hu)
              (mul_le_mul_of_nonneg_left (hg'_le b hb_icc) hv)
        _ = u * bitanFn p Ia.lo Ia.hi Ib.lo Ib.hi a +
              v * bitanFn p Ia.lo Ia.hi Ib.lo Ib.hi b := by
            rw [(bitanContactLeft_spec p h12).2, (bitanContactRight_spec p h12).2]
        _ = bitanFn p Ia.lo Ia.hi Ib.lo Ib.hi x := haff.symm
  · push Not at hex
    rw [grahamEnvelope_eq_of_not_mem_open p xL xU h x hex]; exact hg'_le x hx

/-- Theorem `\label{thm:graham}` (pointwise equality with `convexEnv`): `grahamEnvelope` agrees
with `convexEnv (Icc xL xU) p.eval` on `[xL, xU]`. -/
theorem grahamEnvelope_eq_convexEnv (p : Polynomial ℝ) (xL xU : ℝ) (h : xL ≤ xU) :
    ∀ x ∈ Icc xL xU, grahamEnvelope p xL xU h x = convexEnv (Icc xL xU) p.eval x :=
  (isConvexEnvelope_grahamEnvelope p xL xU h).eqOn_convexEnv (convex_Icc xL xU)

/-- Theorem `\label{thm:graham}` (query bound): Continuous Graham Scan performs at most
`2 * max 1 (deg p)` bitangent evaluations. -/
theorem continuousGrahamQueries_le (p : Polynomial ℝ) (xL xU : ℝ) (h : xL ≤ xU) :
    continuousGrahamQueries p xL xU h ≤ 2 * max 1 p.natDegree := by
  rw [continuousGrahamQueries_def]
  have hpot := (continuousGrahamRun_inv p xL xU h ((convexIntervals p xL xU h).length - 1) le_rfl).2
  have hlen := convexIntervals_length_le p xL xU h
  omega

private noncomputable def compressSorted : List ℝ → List ℝ
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
      if x = y then compressSorted (y :: rest) else x :: compressSorted (y :: rest)

private theorem compressSorted_ne_nil : ∀ {L : List ℝ}, L ≠ [] → compressSorted L ≠ []
  | [], hne => False.elim (hne rfl)
  | [_], _ => by simp [compressSorted]
  | _ :: _ :: _, _ => by
      dsimp only [compressSorted]; split_ifs
      · exact compressSorted_ne_nil (List.cons_ne_nil _ _)
      · exact List.cons_ne_nil _ _

private theorem compressSorted_head : ∀ {L : List ℝ} (hne : L ≠ []),
    (compressSorted L).head (compressSorted_ne_nil hne) = L.head hne
  | [], hne => False.elim (hne rfl)
  | [_], _ => rfl
  | x :: y :: rest, _ => by
      dsimp only [compressSorted]; split_ifs with hxy
      · subst hxy; exact compressSorted_head (List.cons_ne_nil _ _)
      · rfl

private theorem compressSorted_getLast : ∀ {L : List ℝ} (hne : L ≠ []),
    (compressSorted L).getLast (compressSorted_ne_nil hne) = L.getLast hne
  | [], hne => False.elim (hne rfl)
  | [_], _ => rfl
  | _ :: _ :: _, _ => by
      dsimp only [compressSorted]; split_ifs
      · exact compressSorted_getLast (List.cons_ne_nil _ _)
      · rw [List.getLast_cons (compressSorted_ne_nil (List.cons_ne_nil _ _)),
          compressSorted_getLast (List.cons_ne_nil _ _)]; rfl

private theorem compressSorted_subset : ∀ {L : List ℝ} {z : ℝ}, z ∈ compressSorted L → z ∈ L
  | [], _, hz => by simp [compressSorted] at hz
  | [x], _, hz => by simpa [compressSorted] using hz
  | _ :: _ :: _, _, hz => by
      dsimp only [compressSorted] at hz; split_ifs at hz
      · exact List.mem_cons_of_mem _ (compressSorted_subset hz)
      · simp only [List.mem_cons] at hz ⊢
        rcases hz with rfl | hz
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons.mp (compressSorted_subset hz))

private theorem compressSorted_pairwise_lt :
    ∀ {L : List ℝ}, L.Pairwise (· ≤ ·) → (compressSorted L).Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | x :: y :: rest, hpw => by
      have hpw_cons := List.pairwise_cons.mp hpw
      dsimp only [compressSorted]; split_ifs with hxy
      · exact compressSorted_pairwise_lt hpw_cons.2
      · rw [List.pairwise_cons]
        refine ⟨fun z hz ↦ ?_, compressSorted_pairwise_lt hpw_cons.2⟩
        have hxy_lt : x < y := lt_of_le_of_ne (hpw_cons.1 y (List.mem_cons_self ..)) hxy
        rcases List.mem_cons.mp (compressSorted_subset hz) with rfl | hz_rest
        · exact hxy_lt
        · exact hxy_lt.trans_le ((List.pairwise_cons.mp hpw_cons.2).1 z hz_rest)

private theorem compressSorted_isChain {P : ℝ → ℝ → Prop} :
    ∀ {L : List ℝ}, L.IsChain P → (compressSorted L).IsChain P
  | [], _ => List.IsChain.nil
  | [_], _ => List.isChain_singleton _
  | x :: y :: rest, hch => by
      have hch_cons := List.isChain_cons_cons.mp hch
      dsimp only [compressSorted]; split_ifs with hxy
      · exact compressSorted_isChain hch_cons.2
      · have hne_c := compressSorted_ne_nil (List.cons_ne_nil y rest)
        cases hc : compressSorted (y :: rest) with
        | nil => exact False.elim (hne_c hc)
        | cons hd tl =>
            have hhd : hd = y := by
              have h1 := compressSorted_head (List.cons_ne_nil y rest)
              simp only [hc, List.head_cons] at h1; exact h1
            subst hhd
            exact List.isChain_cons_cons.mpr ⟨hch_cons.1, hc ▸ compressSorted_isChain hch_cons.2⟩

/-- Remark `\label{rk:piecewise-bitan}`: on any compact interval `[xL, xU]`, there exist strictly
increasing breakpoints `xL = z 0 < z 1 < ... < z m = xU` such that `convexEnv (Icc xL xU) p.eval`
agrees on each subinterval `[z j, z (j + 1)]` either with `p.eval` (with `p.eval` convex on
`[z j, z (j + 1)]`) or with an affine function `x ↦ s * x + c` touching `p.eval` at `z j` and
`z (j + 1)`. -/
theorem piecewise_bitan_structure (p : Polynomial ℝ) (xL xU : ℝ) (h : xL ≤ xU) :
    ∃ (m : ℕ) (z : Fin (m + 1) → ℝ),
      z 0 = xL ∧ z (Fin.last m) = xU ∧ StrictMono z ∧
        ∀ j : Fin m,
          (EqOn (convexEnv (Icc xL xU) p.eval) p.eval (Icc (z j.castSucc) (z j.succ)) ∧
            ConvexOn ℝ (Icc (z j.castSucc) (z j.succ)) p.eval) ∨
          (∃ s c : ℝ,
            EqOn (convexEnv (Icc xL xU) p.eval) (fun x ↦ s * x + c)
              (Icc (z j.castSucc) (z j.succ)) ∧
            s * z j.castSucc + c = p.eval (z j.castSucc) ∧
            s * z j.succ + c = p.eval (z j.succ)) := by
  obtain ⟨_, L, hL_ne, hL_hd, hL_last, hL_pw, hL_ch⟩ := convexOn_grahamEnvelope_aux p xL xU h
  obtain ⟨ls, hls_def⟩ : ∃ ls, ls = compressSorted L := ⟨_, rfl⟩
  have hls_ne : ls ≠ [] := hls_def ▸ compressSorted_ne_nil hL_ne
  have hls_pos : 1 ≤ ls.length := List.length_pos_iff.mpr hls_ne
  have hls_pw : ls.Pairwise (· < ·) := hls_def ▸ compressSorted_pairwise_lt hL_pw
  have hls_ch := hls_def ▸ compressSorted_isChain hL_ch
  have hls_hd : ls[0]'(by omega) = xL := by
    rw [← List.head_eq_getElem hls_ne]; simp only [hls_def, compressSorted_head hL_ne, hL_hd hL_ne]
  have hls_last : ls[ls.length - 1]'(by omega) = xU := by
    rw [← List.getLast_eq_getElem hls_ne]
    simp only [hls_def, compressSorted_getLast hL_ne, hL_last hL_ne]
  have hstrict : StrictMono (fun i : Fin (ls.length - 1 + 1) ↦ ls[i.1]'(by omega)) :=
    fun i j hij ↦ (List.pairwise_iff_getElem.mp hls_pw) i.1 j.1 (by omega) (by omega) hij
  refine ⟨ls.length - 1, fun i ↦ ls[i.1]'(by omega), hls_hd, hls_last, hstrict, fun j ↦ ?_⟩
  have hsub_icc : Icc (ls[j.1]'(by omega)) (ls[j.1 + 1]'(by omega)) ⊆ Icc xL xU := fun x hx ↦
    ⟨(hls_hd ▸ hstrict.monotone (Fin.zero_le j.castSucc)).trans hx.1,
      hx.2.trans (hls_last ▸ hstrict.monotone (Fin.le_last j.succ))⟩
  have henv_eq := grahamEnvelope_eq_convexEnv p xL xU h
  rcases (List.isChain_iff_getElem.mp hls_ch) j.1 (by omega) with
    ⟨hpoly, hconv⟩ | ⟨s, c, haff, hca, hcb⟩
  · exact Or.inl ⟨fun x hx ↦ by rw [← henv_eq x (hsub_icc hx), hpoly hx], hconv⟩
  · exact Or.inr ⟨s, c, fun x hx ↦ by rw [← henv_eq x (hsub_icc hx), haff hx], hca, hcb⟩

end Papers.arxiv_2604_03871

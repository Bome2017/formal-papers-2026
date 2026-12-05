module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyue Chen, David Šiška, Lukasz Szpruch,
   "Global linear convergence of entropy-regularized softmax policy gradient beyond tabular
   MDPs", arXiv:2605.24939 (v1), https://arxiv.org/abs/2605.24939v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2605_24939.RadialUnboundedness

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Hat-Function Counterexample to Radial Unboundedness

General 1D finite-element hat basis functions, the concrete `N = 3` hat-function bandit example on
`[0, 1]` violating `AspSimplexMaxSet`, exact closed-form integrals `Z_β` and `N_β`, third-order
asymptotics of `log Z_β`, `β * E[f_θ]`, and `KL(π_β | μ)`, and failure of radial unboundedness
orthogonal to `onesVec 4` (`ex:hat_func_short`, `ex:hat_func`) for `arXiv:2605.24939v1`.

## Main declarations

- `Papers.arxiv_2605_24939.hatBasisFun`, `Papers.arxiv_2605_24939.hatBasisFun_nonneg`,
  `Papers.arxiv_2605_24939.sum_hatBasisFun_eq_one`: 1D finite-element hat basis functions and
  simplex partition-of-unity properties on `[x_0, x_N]`.
- `Papers.arxiv_2605_24939.hatGrid3`, `Papers.arxiv_2605_24939.gHat3`,
  `Papers.arxiv_2605_24939.thetaHat3`, `Papers.arxiv_2605_24939.fHat3`,
  `Papers.arxiv_2605_24939.muHat3`, `Papers.arxiv_2605_24939.not_aspSimplexMaxSet_hat3`:
  concrete `N = 3` hat-function feature map on `[0, 1]` with `μ(argmax) = 1/3 > 0`.
- `Papers.arxiv_2605_24939.hatZ`, `Papers.arxiv_2605_24939.hatN`,
  `Papers.arxiv_2605_24939.hatZ_eq`, `Papers.arxiv_2605_24939.hatN_eq`,
  `Papers.arxiv_2605_24939.klDiv_piTheta_hat3`: exact partition function, numerator integral,
  and KL divergence identity along `β • thetaHat3`.
- `Papers.arxiv_2605_24939.hatLogZ_isBigO`, `Papers.arxiv_2605_24939.hatBetaExp_isBigO`,
  `Papers.arxiv_2605_24939.hatKL_isBigO_inv_cube`,
  `Papers.arxiv_2605_24939.hatKL_isBigO_inv_sq`,
  `Papers.arxiv_2605_24939.tendsto_hatKL_log_three`,
  `Papers.arxiv_2605_24939.not_radialUnbounded_klDiv_hat3`: third-order asymptotic expansions,
  finite KL limit `log 3`, and failure of radial unboundedness in `(onesVec 4)ᗮ`.

## Source correspondence

Corresponds to `log_lin_conv_arxiv.tex` (`arXiv:2605.24939v1`):
- `ex:hat_func_short` (`L514–558`) and `ex:hat_func` (`L1559–1735`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology Asymptotics
open scoped ENNReal NNReal InnerProductSpace Interval

namespace Papers.arxiv_2605_24939

/-! ### General 1D Finite-Element Hat Basis Functions -/

section HatBasis

/-- Standard 1D piecewise-linear finite-element hat basis function `g_i(a)` on grid nodes
`x_0, ..., x_N` (`ex:hat_func`). -/
def hatBasisFun {N : ℕ} (x : Fin (N + 1) → ℝ) (i : Fin (N + 1)) (a : ℝ) : ℝ :=
  if hN : N = 0 then 0
  else if h0 : i.1 = 0 then
    if a ∈ Set.Icc (x 0) (x ⟨1, by omega⟩) then
      (x ⟨1, by omega⟩ - a) / (x ⟨1, by omega⟩ - x 0)
    else 0
  else if hlast : i.1 = N then
    if a ∈ Set.Icc (x ⟨N - 1, by omega⟩) (x ⟨N, by omega⟩) then
      (a - x ⟨N - 1, by omega⟩) / (x ⟨N, by omega⟩ - x ⟨N - 1, by omega⟩)
    else 0
  else
    if a ∈ Set.Icc (x ⟨i.1 - 1, by omega⟩) (x i) then
      (a - x ⟨i.1 - 1, by omega⟩) / (x i - x ⟨i.1 - 1, by omega⟩)
    else if a ∈ Set.Icc (x i) (x ⟨i.1 + 1, by omega⟩) then
      (x ⟨i.1 + 1, by omega⟩ - a) / (x ⟨i.1 + 1, by omega⟩ - x i)
    else 0

theorem hatBasisFun_def {N : ℕ} (x : Fin (N + 1) → ℝ) (i : Fin (N + 1)) (a : ℝ) :
    hatBasisFun x i a =
      if hN : N = 0 then 0
      else if h0 : i.1 = 0 then
        if a ∈ Set.Icc (x 0) (x ⟨1, by omega⟩) then
          (x ⟨1, by omega⟩ - a) / (x ⟨1, by omega⟩ - x 0)
        else 0
      else if hlast : i.1 = N then
        if a ∈ Set.Icc (x ⟨N - 1, by omega⟩) (x ⟨N, by omega⟩) then
          (a - x ⟨N - 1, by omega⟩) / (x ⟨N, by omega⟩ - x ⟨N - 1, by omega⟩)
        else 0
      else
        if a ∈ Set.Icc (x ⟨i.1 - 1, by omega⟩) (x i) then
          (a - x ⟨i.1 - 1, by omega⟩) / (x i - x ⟨i.1 - 1, by omega⟩)
        else if a ∈ Set.Icc (x i) (x ⟨i.1 + 1, by omega⟩) then
          (x ⟨i.1 + 1, by omega⟩ - a) / (x ⟨i.1 + 1, by omega⟩ - x i)
        else 0 := by rfl

/-- Every hat basis function is nonnegative everywhere on `ℝ`. -/
theorem hatBasisFun_nonneg {N : ℕ} (x : Fin (N + 1) → ℝ) (i : Fin (N + 1)) (a : ℝ) :
    0 ≤ hatBasisFun x i a := by
  rw [hatBasisFun_def]
  split_ifs with hN h0 ha0 hlast halast haL haR
  · exact le_rfl
  · exact div_nonneg (sub_nonneg.mpr ha0.2) (sub_nonneg.mpr (ha0.1.trans ha0.2))
  · exact le_rfl
  · exact div_nonneg (sub_nonneg.mpr halast.1) (sub_nonneg.mpr (halast.1.trans halast.2))
  · exact le_rfl
  · exact div_nonneg (sub_nonneg.mpr haL.1) (sub_nonneg.mpr (haL.1.trans haL.2))
  · exact div_nonneg (sub_nonneg.mpr haR.2) (sub_nonneg.mpr (haR.1.trans haR.2))
  · exact le_rfl

/-- At a grid node `x i` with `1 ≤ N` and `StrictMono x`, `hatBasisFun x i (x i) = 1`. -/
theorem hatBasisFun_self {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (i : Fin (N + 1)) : hatBasisFun x i (x i) = 1 := by
  rw [hatBasisFun_def]
  split_ifs with hN0 h0 ha0 hlast halast haL _
  · omega
  · have hxi : x i = x 0 := congrArg x (Fin.ext h0)
    have hlt : (0 : Fin (N + 1)) < ⟨1, by omega⟩ := Fin.mk_lt_mk.mpr zero_lt_one
    rw [hxi]
    exact div_self (sub_ne_zero.mpr (hx hlt).ne')
  · exfalso; refine ha0 ?_
    have hxi : x i = x 0 := congrArg x (Fin.ext h0)
    rw [hxi]; exact ⟨le_rfl, (hx (Fin.mk_lt_mk.mpr zero_lt_one)).le⟩
  · have hxi : x i = x ⟨N, Nat.lt_succ_self N⟩ := congrArg x (Fin.ext hlast)
    rw [hxi]; exact div_self (sub_ne_zero.mpr (hx (Fin.mk_lt_mk.mpr (by omega))).ne')
  · exfalso; refine halast ?_
    have hxi : x i = x ⟨N, Nat.lt_succ_self N⟩ := congrArg x (Fin.ext hlast)
    rw [hxi]; exact ⟨(hx (Fin.mk_lt_mk.mpr (by omega))).le, le_rfl⟩
  · exact div_self (sub_ne_zero.mpr (hx (Fin.mk_lt_mk.mpr (by omega))).ne')
  · exfalso; exact haL ⟨(hx (Fin.mk_lt_mk.mpr (by omega))).le, le_rfl⟩
  · exfalso; exact haL ⟨(hx (Fin.mk_lt_mk.mpr (by omega))).le, le_rfl⟩

private lemma hatBasisFun_eq_zero_of_lt_node {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (j : Fin (N + 1)) {k : Fin N} (hjk : j.1 < k.1) {a : ℝ}
    (ha : x k.castSucc < a) : hatBasisFun x j a = 0 := by
  rw [hatBasisFun_def]
  split_ifs with hN0 h0 ha0 hlast _ haL haR
  · rfl
  · exfalso
    exact not_le_of_gt ((hx.monotone (Fin.mk_le_mk.mpr (by omega) :
      (⟨1, by omega⟩ : Fin (N + 1)) ≤ k.castSucc)).trans_lt ha) ha0.2
  · rfl
  · omega
  · rfl
  · exfalso
    exact not_le_of_gt ((hx.monotone (Fin.mk_le_mk.mpr (by omega) :
      j ≤ k.castSucc)).trans_lt ha) haL.2
  · exfalso
    exact not_le_of_gt ((hx.monotone (Fin.mk_le_mk.mpr (by omega) :
      (⟨j.1 + 1, by omega⟩ : Fin (N + 1)) ≤ k.castSucc)).trans_lt ha) haR.2
  · rfl

private lemma hatBasisFun_eq_zero_of_gt_succ {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (j : Fin (N + 1)) {k : Fin N} (hkj : k.1 + 1 < j.1) {a : ℝ}
    (ha : a ≤ x k.succ) : hatBasisFun x j a = 0 := by
  rw [hatBasisFun_def]
  split_ifs with hN0 h0 _ hlast halast haL haR
  · rfl
  · omega
  · omega
  · have hkj' : k.succ ≤ (⟨N - 1, by omega⟩ : Fin (N + 1)) := Fin.mk_le_mk.mpr (by omega)
    rw [le_antisymm (ha.trans (hx.monotone hkj')) halast.1, sub_self, zero_div]
  · rfl
  · have hkj' : k.succ ≤ (⟨j.1 - 1, by omega⟩ : Fin (N + 1)) := Fin.mk_le_mk.mpr (by omega)
    rw [le_antisymm (ha.trans (hx.monotone hkj')) haL.1, sub_self, zero_div]
  · exfalso; exact not_le_of_gt (ha.trans_lt (hx (Fin.mk_lt_mk.mpr hkj))) haR.1
  · rfl

/-- Hat basis functions form a partition of unity on `[x_0, x_N]` whenever `N ≥ 1` and
`StrictMono x`. -/
theorem sum_hatBasisFun_eq_one {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    {a : ℝ} (ha : a ∈ Set.Icc (x 0) (x ⟨N, Nat.lt_succ_self N⟩)) :
    ∑ i : Fin (N + 1), hatBasisFun x i a = 1 := by
  rcases ha.1.eq_or_lt with rfl | hx0_lt
  · rw [Finset.sum_eq_single 0]
    · exact hatBasisFun_self hN hx 0
    · intro j _ hj0
      have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj0)
      rw [hatBasisFun_def]
      split_ifs with hN0 h0 _ hlast hmemL hmemR hmemRR
      · rfl
      · exact absurd (Fin.ext h0) hj0
      · exact absurd (Fin.ext h0) hj0
      · have hsub : x 0 = x ⟨N - 1, by omega⟩ :=
          le_antisymm (hx.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))) hmemL.1
        rw [← hsub, sub_self, zero_div]
      · rfl
      · have hsub : x 0 = x ⟨j.1 - 1, by omega⟩ :=
          le_antisymm (hx.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))) hmemR.1
        rw [← hsub, sub_self, zero_div]
      · exfalso; exact not_le_of_gt (hx (Fin.pos_iff_ne_zero.mpr hj0)) hmemRR.1
      · rfl
    · intro h; exact absurd (Finset.mem_univ 0) h
  · let S : Finset (Fin N) := Finset.univ.filter (fun k : Fin N ↦ a ≤ x k.succ)
    have hS_ne : S.Nonempty := by
      refine ⟨⟨N - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      convert ha.2 using 2; exact Fin.ext (by simp; omega)
    let k : Fin N := S.min' hS_ne
    have ha_le : a ≤ x k.succ := (Finset.mem_filter.mp (S.min'_mem hS_ne)).2
    have hlt_a : x k.castSucc < a := by
      by_cases hk0 : k.1 = 0
      · exact (Fin.ext hk0 : k.castSucc = 0) ▸ hx0_lt
      · have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero hk0
        let k' : Fin N := ⟨k.1 - 1, by omega⟩
        have hk'_not : k' ∉ S := fun hmem ↦
          not_lt_of_ge (S.min'_le k' hmem) (Fin.mk_lt_mk.mpr (Nat.sub_lt hk_pos zero_lt_one))
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk'_not
        have hkeq : k'.succ = k.castSucc := Fin.ext (by simp [k']; omega)
        rwa [← hkeq]
    let i₀ : Fin (N + 1) := k.castSucc
    let i₁ : Fin (N + 1) := k.succ
    have hi_ne : i₀ ≠ i₁ := fun h ↦ Nat.ne_of_lt (Nat.lt_succ_self k.1) (congrArg Fin.val h)
    have hsum : ∑ j : Fin (N + 1), hatBasisFun x j a =
        hatBasisFun x i₀ a + hatBasisFun x i₁ a := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ i₁⟩)]
      have hzero : ∑ j ∈ (Finset.univ.erase i₀).erase i₁, hatBasisFun x j a = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hj
        rcases lt_or_gt_of_ne (fun h ↦ hj.2.1 (Fin.ext h) : j.1 ≠ k.1) with hlt | hgt
        · exact hatBasisFun_eq_zero_of_lt_node hN hx j hlt hlt_a
        · have hjv1 : j.1 ≠ k.1 + 1 := fun h ↦ hj.1 (Fin.ext h)
          exact hatBasisFun_eq_zero_of_gt_succ hN hx j (by omega) ha_le
      rw [hzero, add_zero]
    have hi₀_val : hatBasisFun x i₀ a = (x i₁ - a) / (x i₁ - x i₀) := by
      rw [hatBasisFun_def]
      split_ifs with hN0 h0 ha0 hlast _ haL haR
      · omega
      · have hi₀0 : i₀ = 0 := Fin.ext h0
        have hi₁1 : i₁ = ⟨1, by omega⟩ := Fin.ext (by simp [i₁, show k.1 = 0 from h0])
        rw [← hi₀0, ← hi₁1]
      · exfalso
        have hi₀0 : i₀ = 0 := Fin.ext h0
        have hi₁1 : i₁ = ⟨1, by omega⟩ := Fin.ext (by simp [i₁, show k.1 = 0 from h0])
        exact ha0 ⟨by change x 0 ≤ a; rw [← hi₀0]; exact hlt_a.le,
          by change a ≤ x ⟨1, by omega⟩; rw [← hi₁1]; exact ha_le⟩
      · have : i₀.1 < N := k.2; omega
      · have : i₀.1 < N := k.2; omega
      · exfalso; exact not_le_of_gt hlt_a haL.2
      · have hi₁_eq : (⟨i₀.1 + 1, by omega⟩ : Fin (N + 1)) = i₁ := Fin.ext rfl
        rw [hi₁_eq]
      · exfalso
        have hi₁_eq : (⟨i₀.1 + 1, by omega⟩ : Fin (N + 1)) = i₁ := Fin.ext rfl
        exact haR ⟨hlt_a.le, hi₁_eq ▸ ha_le⟩
    have hi₁_val : hatBasisFun x i₁ a = (a - x i₀) / (x i₁ - x i₀) := by
      rw [hatBasisFun_def]
      split_ifs with hN0 h0 _ hlast halast haL _
      · omega
      · simp [i₁] at h0
      · simp [i₁] at h0
      · have hprev_eq : (⟨N - 1, by omega⟩ : Fin (N + 1)) = i₀ :=
          Fin.ext (by simp [i₀, ← hlast, i₁])
        have hlast_eq : (⟨N, by omega⟩ : Fin (N + 1)) = i₁ := Fin.ext hlast.symm
        rw [hprev_eq, hlast_eq]
      · exfalso
        have hprev_eq : (⟨N - 1, by omega⟩ : Fin (N + 1)) = i₀ :=
          Fin.ext (by simp [i₀, ← hlast, i₁])
        have hlast_eq : (⟨N, by omega⟩ : Fin (N + 1)) = i₁ := Fin.ext hlast.symm
        exact halast ⟨by rw [hprev_eq]; exact hlt_a.le, by rw [hlast_eq]; exact ha_le⟩
      · have hprev_eq : (⟨i₁.1 - 1, by omega⟩ : Fin (N + 1)) = i₀ := Fin.ext (by simp [i₀, i₁])
        rw [hprev_eq]
      · exfalso
        have hprev_eq : (⟨i₁.1 - 1, by omega⟩ : Fin (N + 1)) = i₀ := Fin.ext (by simp [i₀, i₁])
        exact haL ⟨hprev_eq ▸ hlt_a.le, ha_le⟩
      · exfalso
        have hprev_eq : (⟨i₁.1 - 1, by omega⟩ : Fin (N + 1)) = i₀ := Fin.ext (by simp [i₀, i₁])
        exact haL ⟨hprev_eq ▸ hlt_a.le, ha_le⟩
    have hdenom : x i₁ - x i₀ ≠ 0 :=
      sub_ne_zero.mpr (hx (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.1))).ne'
    rw [hsum, hi₀_val, hi₁_val, ← add_div]
    field_simp
    ring

end HatBasis

/-! ### Concrete `N = 3` Hat-Function Bandit Example -/

section HatCounterexampleModel

/-- Uniform `4`-node grid `x₀ = 0, x₁ = 1/3, x₂ = 2/3, x₃ = 1` on `[0, 1]`. -/
def hatGrid3 : Fin 4 → ℝ := ![0, 1 / 3, 2 / 3, 1]

theorem hatGrid3_def : hatGrid3 = ![0, 1 / 3, 2 / 3, 1] := by rfl

theorem strictMono_hatGrid3 : StrictMono hatGrid3 := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
  fin_cases i <;> norm_num [hatGrid3_def]

private lemma hatGrid3_apply (i : Fin 4) : hatGrid3 i = (i.1 : ℝ) / 3 := by
  fin_cases i <;> norm_num [hatGrid3_def]

private lemma dite_true_of {P : Prop} [Decidable P] (h : P) {α : Sort*}
    (t : P → α) (e : ¬ P → α) : (if h' : P then t h' else e h') = t h := by
  split_ifs; rfl

private lemma dite_false_of {P : Prop} [Decidable P] (h : ¬ P) {α : Sort*}
    (t : P → α) (e : ¬ P → α) : (if h' : P then t h' else e h') = e h := by
  split_ifs; rfl

theorem hatBasisFun_hatGrid3_zero {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    hatBasisFun hatGrid3 0 a = max 0 (1 - 3 * a) := by
  rw [hatBasisFun_def, dite_false_of (by decide : (3 : ℕ) ≠ 0),
    dite_true_of (by decide : (0 : Fin 4).1 = 0)]
  split_ifs with hmem
  · simp only [hatGrid3_apply, Set.mem_Icc] at hmem ⊢
    norm_num at hmem ⊢
    rw [max_eq_right (by linarith [hmem.2])]; ring
  · simp only [hatGrid3_apply, Set.mem_Icc, not_and, not_le] at hmem
    norm_num at hmem
    rw [max_eq_left]; linarith [hmem ha.1]

theorem hatBasisFun_hatGrid3_one (a : ℝ) :
    hatBasisFun hatGrid3 1 a = max 0 (min (3 * a) (2 - 3 * a)) := by
  rw [hatBasisFun_def, dite_false_of (by decide : (3 : ℕ) ≠ 0),
    dite_false_of (by decide : (1 : Fin 4).1 ≠ 0),
    dite_false_of (by decide : (1 : Fin 4).1 ≠ 3)]
  split_ifs with h1 h2
  · simp only [hatGrid3_apply, Set.mem_Icc] at h1 ⊢
    norm_num at h1 ⊢
    rw [min_eq_left (by linarith [h1.2]), max_eq_right (by linarith [h1.1])]; ring
  · simp only [hatGrid3_apply, Set.mem_Icc, not_and, not_le] at h1 h2 ⊢
    norm_num at h1 h2 ⊢
    have hgt := h1 (by linarith [h2.1])
    rw [min_eq_right (by linarith), max_eq_right (by linarith [h2.2])]; ring
  · simp only [hatGrid3_apply, Set.mem_Icc, not_and, not_le] at h1 h2
    norm_num at h1 h2
    rcases le_or_gt a 0 with ha0 | ha0
    · rw [max_eq_left ((min_le_left _ _).trans (by linarith))]
    · rcases le_or_gt a (1 / 3) with h13 | h13
      · exact False.elim (h13.not_gt (h1 ha0.le))
      · rw [max_eq_left ((min_le_right _ _).trans (by linarith [h2 h13.le]))]

theorem hatBasisFun_hatGrid3_two (a : ℝ) :
    hatBasisFun hatGrid3 2 a = max 0 (min (3 * a - 1) (3 - 3 * a)) := by
  rw [hatBasisFun_def, dite_false_of (by decide : (3 : ℕ) ≠ 0),
    dite_false_of (by decide : (2 : Fin 4).1 ≠ 0),
    dite_false_of (by decide : (2 : Fin 4).1 ≠ 3)]
  split_ifs with h1 h2
  · simp only [hatGrid3_apply, Set.mem_Icc] at h1 ⊢
    norm_num at h1 ⊢
    rw [min_eq_left (by linarith [h1.2]), max_eq_right (by linarith [h1.1])]; ring
  · simp only [hatGrid3_apply, Set.mem_Icc, not_and, not_le] at h1 h2 ⊢
    norm_num at h1 h2 ⊢
    have hgt := h1 (by linarith [h2.1])
    rw [min_eq_right (by linarith), max_eq_right (by linarith [h2.2])]; ring
  · simp only [hatGrid3_apply, Set.mem_Icc, not_and, not_le] at h1 h2
    norm_num at h1 h2
    rcases le_or_gt a (1 / 3) with ha13 | ha13
    · rw [max_eq_left ((min_le_left _ _).trans (by linarith))]
    · rcases le_or_gt a (2 / 3) with h23 | h23
      · exact False.elim (h23.not_gt (h1 ha13.le))
      · rw [max_eq_left ((min_le_right _ _).trans (by linarith [h2 h23.le]))]

theorem hatBasisFun_hatGrid3_three {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    hatBasisFun hatGrid3 3 a = max 0 (3 * a - 2) := by
  rw [hatBasisFun_def, dite_false_of (by decide : (3 : ℕ) ≠ 0),
    dite_false_of (by decide : (3 : Fin 4).1 ≠ 0),
    dite_true_of (by decide : (3 : Fin 4).1 = 3)]
  split_ifs with hmem
  · simp only [hatGrid3_apply, Set.mem_Icc] at hmem ⊢
    norm_num at hmem ⊢
    rw [max_eq_right (by linarith [hmem.1])]; ring
  · simp only [hatGrid3_apply, Set.mem_Icc, not_and, not_le] at hmem
    norm_num at hmem
    rw [max_eq_left]; by_contra! hlt
    have hge : 2 / 3 ≤ a := by linarith
    linarith [hmem hge, ha.2]

/-- Four-dimensional hat-function feature map `g(s, a) = (g_0(a), g_1(a), g_2(a), g_3(a))`
on `PUnit × [0, 1]` (`ex:hat_func_short`, `ex:hat_func`). -/
def gHat3 : PUnit.{1} × Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 4) :=
  fun p ↦ WithLp.toLp 2 (fun i ↦ hatBasisFun hatGrid3 i p.2.1)

theorem gHat3_def :
    gHat3 = fun p ↦ WithLp.toLp 2 (fun i ↦ hatBasisFun hatGrid3 i p.2.1) := by rfl

@[simp]
theorem gHat3_apply (s : PUnit.{1}) (a : Set.Icc (0 : ℝ) 1) (i : Fin 4) :
    gHat3 (s, a) i = hatBasisFun hatGrid3 i a.1 := by rfl

theorem gHat3_nonneg (s : PUnit.{1}) (a : Set.Icc (0 : ℝ) 1) (i : Fin 4) :
    0 ≤ gHat3 (s, a) i :=
  hatBasisFun_nonneg hatGrid3 i a.1

theorem sum_gHat3_eq_one (s : PUnit.{1}) (a : Set.Icc (0 : ℝ) 1) :
    ∑ i : Fin 4, gHat3 (s, a) i = 1 := by
  simp only [gHat3_apply]
  have ha : a.1 ∈ Set.Icc (hatGrid3 0) (hatGrid3 ⟨3, by decide⟩) := by
    simp only [hatGrid3_apply]; norm_num
  exact sum_hatBasisFun_eq_one (N := 3) (by decide) strictMono_hatGrid3 ha

theorem norm_gHat3_le_one (s : PUnit.{1}) (a : Set.Icc (0 : ℝ) 1) : ‖gHat3 (s, a)‖ ≤ 1 := by
  have hsq : ‖gHat3 (s, a)‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin 4, ‖gHat3 (s, a) i‖ ^ 2
        = ∑ i : Fin 4, (gHat3 (s, a) i) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_of_nonneg (gHat3_nonneg s a i)]
      _ ≤ ∑ i : Fin 4, gHat3 (s, a) i := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h0 : 0 ≤ gHat3 (s, a) i := gHat3_nonneg s a i
          have hle : gHat3 (s, a) i ≤ 1 :=
            (Finset.single_le_sum (fun j _ ↦ gHat3_nonneg s a j) (Finset.mem_univ i)).trans_eq
              (sum_gHat3_eq_one s a)
          nlinarith
      _ = 1 := sum_gHat3_eq_one s a
  nlinarith [norm_nonneg (gHat3 (s, a))]

theorem continuous_gHat3 : Continuous gHat3 := by
  have hcont : Continuous (fun a : Set.Icc (0 : ℝ) 1 ↦
      WithLp.toLp 2 (fun i : Fin 4 ↦ hatBasisFun hatGrid3 i a.1)) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;> dsimp only
    · rw [show (fun a : Set.Icc (0 : ℝ) 1 ↦ hatBasisFun hatGrid3 ⟨0, by decide⟩ a.1) =
          fun a ↦ max 0 (1 - 3 * a.1) from funext fun a ↦ hatBasisFun_hatGrid3_zero a.2]
      exact continuous_const.max
        (continuous_const.sub (continuous_const.mul continuous_subtype_val))
    · rw [show (fun a : Set.Icc (0 : ℝ) 1 ↦ hatBasisFun hatGrid3 ⟨1, by decide⟩ a.1) =
          fun a ↦ max 0 (min (3 * a.1) (2 - 3 * a.1)) from
          funext fun a ↦ hatBasisFun_hatGrid3_one a.1]
      exact continuous_const.max ((continuous_const.mul continuous_subtype_val).min
        (continuous_const.sub (continuous_const.mul continuous_subtype_val)))
    · rw [show (fun a : Set.Icc (0 : ℝ) 1 ↦ hatBasisFun hatGrid3 ⟨2, by decide⟩ a.1) =
          fun a ↦ max 0 (min (3 * a.1 - 1) (3 - 3 * a.1)) from
          funext fun a ↦ hatBasisFun_hatGrid3_two a.1]
      exact continuous_const.max
        (((continuous_const.mul continuous_subtype_val).sub continuous_const).min
          (continuous_const.sub (continuous_const.mul continuous_subtype_val)))
    · rw [show (fun a : Set.Icc (0 : ℝ) 1 ↦ hatBasisFun hatGrid3 ⟨3, by decide⟩ a.1) =
          fun a ↦ max 0 (3 * a.1 - 2) from funext fun a ↦ hatBasisFun_hatGrid3_three a.2]
      exact continuous_const.max
        ((continuous_const.mul continuous_subtype_val).sub continuous_const)
  exact hcont.comp continuous_snd

theorem measurable_gHat3 : Measurable gHat3 :=
  continuous_gHat3.measurable

/-- Counterexample parameter vector `θ = (-1, 1, 1, -1) ∈ 1^⊥`. -/
def thetaHat3 : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![-1, 1, 1, -1]

theorem thetaHat3_def : thetaHat3 = WithLp.toLp 2 ![-1, 1, 1, -1] := by rfl

@[simp]
theorem thetaHat3_apply (i : Fin 4) : thetaHat3 i = (![-1, 1, 1, -1] : Fin 4 → ℝ) i := by rfl

theorem thetaHat3_ne_zero : thetaHat3 ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) h
  norm_num [thetaHat3_apply] at h0

theorem inner_thetaHat3_onesVec : ⟪thetaHat3, onesVec 4⟫_ℝ = 0 := by
  rw [inner_onesVec_right, Fin.sum_univ_four]
  norm_num [thetaHat3_apply]

/-- Piecewise-linear score `f_θ(a)` induced by `thetaHat3` on `[0, 1]`. -/
def fHat3 (a : ℝ) : ℝ :=
  if a < 1 / 3 then 6 * a - 1 else if a < 2 / 3 then 1 else 5 - 6 * a

theorem fHat3_def (a : ℝ) :
    fHat3 a = if a < 1 / 3 then 6 * a - 1 else if a < 2 / 3 then 1 else 5 - 6 * a := by rfl

theorem fHat3_eq_min (a : ℝ) : fHat3 a = min 1 (min (6 * a - 1) (5 - 6 * a)) := by
  rw [fHat3_def]
  split_ifs with h1 h2
  · rw [show min (6 * a - 1) (5 - 6 * a) = 6 * a - 1 from min_eq_left (by linarith),
      min_eq_right (by linarith)]
  · exact (min_eq_left (le_min (by linarith) (by linarith))).symm
  · rw [show min (6 * a - 1) (5 - 6 * a) = 5 - 6 * a from min_eq_right (by linarith),
      min_eq_right (by linarith)]

theorem continuous_fHat3 : Continuous fHat3 := by
  rw [show fHat3 = fun a ↦ min 1 (min (6 * a - 1) (5 - 6 * a)) from funext fHat3_eq_min]
  exact continuous_const.min (((continuous_const.mul continuous_id).sub continuous_const).min
    (continuous_const.sub (continuous_const.mul continuous_id)))

theorem fHat3_le_one (a : ℝ) : fHat3 a ≤ 1 := by
  rw [fHat3_eq_min]
  exact min_le_left _ _

theorem fHat3_eq_one_iff {a : ℝ} : fHat3 a = 1 ↔ a ∈ Set.Icc (1 / 3) (2 / 3) := by
  rw [fHat3_eq_min, Set.mem_Icc]
  constructor
  · intro h
    have hle1 : 1 ≤ min (6 * a - 1) (5 - 6 * a) := (le_min_iff.mp h.ge).2
    exact ⟨by linarith [hle1.trans (min_le_left _ _)],
      by linarith [hle1.trans (min_le_right _ _)]⟩
  · intro ⟨h1, h2⟩
    exact min_eq_left (le_min (by linarith) (by linarith))

theorem inner_thetaHat3_gHat3 (a : Set.Icc (0 : ℝ) 1) :
    ⟪thetaHat3, gHat3 ((), a)⟫_ℝ = fHat3 a.1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial, thetaHat3_apply, gHat3_apply,
    hatBasisFun_hatGrid3_zero a.2, hatBasisFun_hatGrid3_one a.1,
    hatBasisFun_hatGrid3_two a.1, hatBasisFun_hatGrid3_three a.2, fHat3_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have ha0 : 0 ≤ a.1 := a.2.1
  have ha1 : a.1 ≤ 1 := a.2.2
  split_ifs with h13 h23
  · rw [max_eq_right (by linarith), min_eq_left (by linarith), max_eq_right (by linarith),
      max_eq_left ((min_le_left _ _).trans (by linarith)), max_eq_left (by linarith)]
    ring
  · rw [max_eq_left (by linarith), min_eq_right (by linarith), max_eq_right (by linarith),
      min_eq_left (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · rw [max_eq_left (by linarith), max_eq_left ((min_le_right _ _).trans (by linarith)),
      min_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    ring

/-- Uniform Lebesgue probability measure restricted to `Set.Icc (0 : ℝ) 1`. -/
def muHat3 : Measure (Set.Icc (0 : ℝ) 1) := Measure.comap Subtype.val volume

theorem muHat3_def : muHat3 = Measure.comap Subtype.val volume := by rfl

private lemma measurableEmbedding_icc01 :
    MeasurableEmbedding (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Icc

theorem muHat3_apply (s : Set (Set.Icc (0 : ℝ) 1)) :
    muHat3 s = volume (Subtype.val '' s) := by
  rw [muHat3_def]
  exact measurableEmbedding_icc01.comap_apply volume s

instance instIsProbabilityMeasureMuHat3 : IsProbabilityMeasure muHat3 where
  measure_univ := by
    rw [muHat3_apply, Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq,
      Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

instance instIsOpenPosMeasureMuHat3 : muHat3.IsOpenPosMeasure where
  open_pos U hU hU_ne := by
    rw [muHat3_apply]
    obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨x, hxV⟩ := hU_ne
    have hx_cl : x.1 ∈ closure (Set.Ioo (0 : ℝ) 1) :=
      (closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)).symm ▸ x.2
    obtain ⟨y, hyV, hy_ioo⟩ := mem_closure_iff.mp hx_cl V hV_open hxV
    have h_ne_zero : volume (V ∩ Set.Ioo (0 : ℝ) 1) ≠ 0 :=
      (hV_open.inter isOpen_Ioo).measure_ne_zero volume ⟨y, hyV, hy_ioo⟩
    have h_sub : V ∩ Set.Ioo (0 : ℝ) 1 ⊆ Subtype.val '' (Subtype.val ⁻¹' V) := fun z hz ↦
      ⟨⟨z, Set.Ioo_subset_Icc_self hz.2⟩, hz.1, rfl⟩
    exact fun hzero ↦ h_ne_zero (measure_mono_null h_sub hzero)

theorem integral_muHat3 (F : ℝ → ℝ) :
    (∫ a : Set.Icc (0 : ℝ) 1, F a.1 ∂muHat3) = ∫ a in (0 : ℝ)..1, F a := by
  rw [muHat3_def, integral_subtype_comap measurableSet_Icc F, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]

theorem argmax_gHat3_thetaHat3 :
    argmaxFeatureSet gHat3 () thetaHat3 = Subtype.val ⁻¹' Set.Icc (1 / 3) (2 / 3) := by
  ext a
  rw [mem_argmaxFeatureSet_iff, Set.mem_preimage, ← fHat3_eq_one_iff]
  simp_rw [inner_thetaHat3_gHat3]
  refine ⟨fun h ↦ ?_, fun h a' ↦ h.symm ▸ fHat3_le_one a'.1⟩
  have hmax := h ⟨1 / 2, by norm_num⟩
  rw [fHat3_eq_one_iff.mpr (by norm_num)] at hmax
  exact le_antisymm (fHat3_le_one a.1) hmax

theorem muHat3_argmax_eq : muHat3 (argmaxFeatureSet gHat3 () thetaHat3) = 1 / 3 := by
  rw [argmax_gHat3_thetaHat3, muHat3_apply]
  have himg : Subtype.val '' (Subtype.val ⁻¹' Set.Icc (1 / 3 : ℝ) (2 / 3) :
      Set (Set.Icc (0 : ℝ) 1)) = Set.Icc (1 / 3 : ℝ) (2 / 3) := by
    rw [Subtype.image_preimage_coe]
    exact Set.inter_eq_right.mpr (Set.Icc_subset_Icc (by norm_num) (by norm_num))
  rw [himg, Real.volume_Icc, show (2 / 3 - 1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num,
    ENNReal.ofReal_inv_of_pos (by norm_num), one_div]
  norm_num

/-- `gHat3` fails `AspSimplexMaxSet` since `thetaHat3 ⊥ onesVec 4` has maximizer set of measure
`1/3 > 0` (`ex:hat_func_short`, `ex:hat_func`). -/
theorem not_aspSimplexMaxSet_hat3 : ¬ AspSimplexMaxSet muHat3 gHat3 := by
  intro h
  have h0 := h.measure_argmaxFeatureSet_eq_zero () thetaHat3_ne_zero inner_thetaHat3_onesVec
  rw [muHat3_argmax_eq] at h0
  norm_num at h0

end HatCounterexampleModel

/-! ### Exact Partition Function, Numerator Integral, and KL Identity -/

section HatIntegrals

/-- Partition function `Z_β = ∫_0^1 exp(β f_θ(a)) da` for the `N = 3` hat-function example. -/
def hatZ (β : ℝ) : ℝ := ∫ a in (0 : ℝ)..1, Real.exp (β * fHat3 a)

theorem hatZ_def (β : ℝ) : hatZ β = ∫ a in (0 : ℝ)..1, Real.exp (β * fHat3 a) := by rfl

/-- Numerator integral `N_β = ∫_0^1 f_θ(a) exp(β f_θ(a)) da` for the `N = 3` hat-function
example. -/
def hatN (β : ℝ) : ℝ := ∫ a in (0 : ℝ)..1, fHat3 a * Real.exp (β * fHat3 a)

theorem hatN_def (β : ℝ) : hatN β = ∫ a in (0 : ℝ)..1, fHat3 a * Real.exp (β * fHat3 a) := by rfl

theorem softmaxPartition_hat3 (β : ℝ) :
    softmaxPartition muHat3
      (featureScore gHat3 measurable_gHat3 norm_gHat3_le_one (β • thetaHat3)) () = hatZ β := by
  rw [softmaxPartition_def, hatZ_def]
  have h_eq : (fun a : Set.Icc (0 : ℝ) 1 ↦
      Real.exp (featureScore gHat3 measurable_gHat3 norm_gHat3_le_one (β • thetaHat3) ((), a))) =
      fun a ↦ Real.exp (β * fHat3 a.1) := by
    ext a
    rw [featureScore_apply, real_inner_smul_left, inner_thetaHat3_gHat3]
  rw [h_eq, integral_muHat3 (fun a ↦ Real.exp (β * fHat3 a))]

theorem hatZ_pos (β : ℝ) : 0 < hatZ β := by
  rw [← softmaxPartition_hat3 β]
  exact softmaxPartition_pos muHat3 _ ()

private lemma fHat3_eq_on_left {a : ℝ} (ha : a ∈ Set.uIcc (0 : ℝ) (1 / 3)) :
    fHat3 a = 6 * a - 1 := by
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)] at ha
  rw [fHat3_def]
  split_ifs with h1 h2
  · rfl
  · linarith [ha.2]
  · linarith [ha.2]

private lemma fHat3_eq_on_mid {a : ℝ} (ha : a ∈ Set.uIcc (1 / 3 : ℝ) (2 / 3)) :
    fHat3 a = 1 := by
  rw [Set.uIcc_of_le (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3)] at ha
  exact fHat3_eq_one_iff.mpr ha

private lemma fHat3_eq_on_right {a : ℝ} (ha : a ∈ Set.uIcc (2 / 3 : ℝ) 1) :
    fHat3 a = 5 - 6 * a := by
  rw [Set.uIcc_of_le (by norm_num : (2 / 3 : ℝ) ≤ 1)] at ha
  rw [fHat3_def]
  split_ifs with h1 h2
  · linarith [ha.1]
  · linarith [ha.1]
  · rfl

private lemma exp_neg_self_eq (β : ℝ) : Real.exp (-β) = Real.exp β * Real.exp (-2 * β) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- Exact closed form `Z_β = (exp β / 3) * (1 + (1 - exp (-2 * β)) / β)` for `β > 0`
(`ex:hat_func_short`, `ex:hat_func`). -/
theorem hatZ_eq {β : ℝ} (hβ : 0 < β) :
    hatZ β = (Real.exp β / 3) * (1 + (1 - Real.exp (-2 * β)) / β) := by
  have hb : β ≠ 0 := hβ.ne'
  have hcont : Continuous (fun a : ℝ ↦ Real.exp (β * fHat3 a)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_fHat3)
  rw [hatZ_def, ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (1 / 3)) (hcont.intervalIntegrable (1 / 3) 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (1 / 3) (2 / 3)) (hcont.intervalIntegrable (2 / 3) 1)]
  have hL : ∫ a in (0 : ℝ)..(1 / 3), Real.exp (β * fHat3 a) =
      (Real.exp β - Real.exp (-β)) / (6 * β) := by
    have hderiv : ∀ a ∈ Set.uIcc (0 : ℝ) (1 / 3),
        HasDerivAt (fun t ↦ (1 / (6 * β)) * Real.exp (β * (6 * t - 1)))
          (Real.exp (β * (6 * a - 1))) a := fun a _ ↦ by
      have hlin : HasDerivAt (fun t ↦ β * (6 * t - 1)) (6 * β) a :=
        ((((hasDerivAt_id a).const_mul 6).sub_const 1).const_mul β).congr_deriv (by ring)
      exact (hlin.exp.const_mul (1 / (6 * β))).congr_deriv (by field_simp)
    have hint : IntervalIntegrable (fun a ↦ Real.exp (β * (6 * a - 1))) volume 0 (1 / 3) :=
      (Real.continuous_exp.comp (continuous_const.mul
        ((continuous_const.mul continuous_id).sub continuous_const))).intervalIntegrable 0 (1 / 3)
    rw [intervalIntegral.integral_congr fun a ha ↦ by rw [fHat3_eq_on_left ha],
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    norm_num; field_simp
  have hM : ∫ a in (1 / 3 : ℝ)..(2 / 3), Real.exp (β * fHat3 a) = Real.exp β / 3 := by
    rw [intervalIntegral.integral_congr fun a ha ↦ by rw [fHat3_eq_on_mid ha, mul_one],
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hR : ∫ a in (2 / 3 : ℝ)..1, Real.exp (β * fHat3 a) =
      (Real.exp β - Real.exp (-β)) / (6 * β) := by
    have hderiv : ∀ a ∈ Set.uIcc (2 / 3 : ℝ) 1,
        HasDerivAt (fun t ↦ -(1 / (6 * β)) * Real.exp (β * (5 - 6 * t)))
          (Real.exp (β * (5 - 6 * a))) a := fun a _ ↦ by
      have hlin : HasDerivAt (fun t ↦ β * (5 - 6 * t)) (-6 * β) a :=
        (((hasDerivAt_const a (5 : ℝ)).sub ((hasDerivAt_id a).const_mul 6)).const_mul
          β).congr_deriv (by ring)
      exact (hlin.exp.const_mul (-(1 / (6 * β)))).congr_deriv (by field_simp)
    have hint : IntervalIntegrable (fun a ↦ Real.exp (β * (5 - 6 * a))) volume (2 / 3) 1 :=
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub (continuous_const.mul continuous_id)))).intervalIntegrable (2 / 3) 1
    rw [intervalIntegral.integral_congr fun a ha ↦ by rw [fHat3_eq_on_right ha],
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    norm_num; field_simp; ring
  rw [hL, hM, hR, exp_neg_self_eq β]
  field_simp; ring

/-- Exact closed form for `N_β = ∫_0^1 f_θ(a) exp(β f_θ(a)) da` when `β > 0` (`ex:hat_func`). -/
theorem hatN_eq {β : ℝ} (hβ : 0 < β) :
    hatN β = (Real.exp β / 3) *
      (1 + 1 / β - 1 / β ^ 2 + Real.exp (-2 * β) * (1 / β + 1 / β ^ 2)) := by
  have hb : β ≠ 0 := hβ.ne'
  have hcont : Continuous (fun a : ℝ ↦ fHat3 a * Real.exp (β * fHat3 a)) :=
    continuous_fHat3.mul (Real.continuous_exp.comp (continuous_const.mul continuous_fHat3))
  rw [hatN_def, ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (1 / 3)) (hcont.intervalIntegrable (1 / 3) 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (1 / 3) (2 / 3)) (hcont.intervalIntegrable (2 / 3) 1)]
  have hL : ∫ a in (0 : ℝ)..(1 / 3), fHat3 a * Real.exp (β * fHat3 a) =
      ((β - 1) * Real.exp β + (β + 1) * Real.exp (-β)) / (6 * β ^ 2) := by
    have hderiv : ∀ a ∈ Set.uIcc (0 : ℝ) (1 / 3),
        HasDerivAt (fun t ↦ (((6 * t - 1) * β - 1) / (6 * β ^ 2)) * Real.exp (β * (6 * t - 1)))
          ((6 * a - 1) * Real.exp (β * (6 * a - 1))) a := fun a _ ↦ by
      have hlin : HasDerivAt (fun t ↦ β * (6 * t - 1)) (6 * β) a :=
        ((((hasDerivAt_id a).const_mul 6).sub_const 1).const_mul β).congr_deriv (by ring)
      have hpoly : HasDerivAt (fun t ↦ ((6 * t - 1) * β - 1) / (6 * β ^ 2)) (1 / β) a :=
        ((((((hasDerivAt_id a).const_mul 6).sub_const 1).mul_const β).sub_const 1).div_const
          (6 * β ^ 2)).congr_deriv (by field_simp)
      exact (hpoly.mul hlin.exp).congr_deriv (by field_simp; ring)
    have hint : IntervalIntegrable
        (fun a ↦ (6 * a - 1) * Real.exp (β * (6 * a - 1))) volume 0 (1 / 3) :=
      (((continuous_const.mul continuous_id).sub continuous_const).mul
        (Real.continuous_exp.comp (continuous_const.mul
          ((continuous_const.mul continuous_id).sub continuous_const)))).intervalIntegrable
        0 (1 / 3)
    rw [intervalIntegral.integral_congr fun a ha ↦ by rw [fHat3_eq_on_left ha],
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    norm_num; field_simp; ring
  have hM : ∫ a in (1 / 3 : ℝ)..(2 / 3), fHat3 a * Real.exp (β * fHat3 a) = Real.exp β / 3 := by
    rw [intervalIntegral.integral_congr fun a ha ↦ by rw [fHat3_eq_on_mid ha, one_mul, mul_one],
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hR : ∫ a in (2 / 3 : ℝ)..1, fHat3 a * Real.exp (β * fHat3 a) =
      ((β - 1) * Real.exp β + (β + 1) * Real.exp (-β)) / (6 * β ^ 2) := by
    have hderiv : ∀ a ∈ Set.uIcc (2 / 3 : ℝ) 1,
        HasDerivAt
          (fun t ↦ -(((5 - 6 * t) * β - 1) / (6 * β ^ 2)) * Real.exp (β * (5 - 6 * t)))
          ((5 - 6 * a) * Real.exp (β * (5 - 6 * a))) a := fun a _ ↦ by
      have hlin : HasDerivAt (fun t ↦ β * (5 - 6 * t)) (-6 * β) a :=
        (((hasDerivAt_const a (5 : ℝ)).sub ((hasDerivAt_id a).const_mul 6)).const_mul
          β).congr_deriv (by ring)
      have hpoly : HasDerivAt (fun t ↦ -(((5 - 6 * t) * β - 1) / (6 * β ^ 2))) (1 / β) a :=
        (((((hasDerivAt_const a (5 : ℝ)).sub
          ((hasDerivAt_id a).const_mul 6)).mul_const β).sub_const 1).div_const
          (6 * β ^ 2)).neg.congr_deriv (by field_simp; ring)
      exact (hpoly.mul hlin.exp).congr_deriv (by field_simp; ring)
    have hint : IntervalIntegrable
        (fun a ↦ (5 - 6 * a) * Real.exp (β * (5 - 6 * a))) volume (2 / 3) 1 :=
      ((continuous_const.sub (continuous_const.mul continuous_id)).mul
        (Real.continuous_exp.comp (continuous_const.mul
          (continuous_const.sub (continuous_const.mul continuous_id))))).intervalIntegrable
        (2 / 3) 1
    rw [intervalIntegral.integral_congr fun a ha ↦ by rw [fHat3_eq_on_right ha],
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    norm_num; field_simp; ring
  rw [hL, hM, hR, exp_neg_self_eq β]
  field_simp; ring

/-- Identity `KL(π_{β θ} | μ) = β (N_β / Z_β) - log Z_β` for the `N = 3` hat-function example. -/
theorem klDiv_piTheta_hat3 (β : ℝ) :
    (klDiv (piTheta muHat3 gHat3 measurable_gHat3 norm_gHat3_le_one (β • thetaHat3) ())
      muHat3).toReal = β * (hatN β / hatZ β) - Real.log (hatZ β) := by
  let f := featureScore gHat3 measurable_gHat3 norm_gHat3_le_one (β • thetaHat3)
  have hf_val : ∀ a : Set.Icc (0 : ℝ) 1, f ((), a) = β * fHat3 a.1 := fun a ↦ by
    rw [featureScore_apply, real_inner_smul_left, inner_thetaHat3_gHat3]
  have hZ_eq : softmaxPartition muHat3 f () = hatZ β := softmaxPartition_hat3 β
  have hZ_ne : hatZ β ≠ 0 := (hatZ_pos β).ne'
  rw [piTheta_def, toReal_klDiv_softmaxPolicy_mu, integral_softmaxPolicy]
  have h_integrand : (fun a : Set.Icc (0 : ℝ) 1 ↦
      softmaxDensity muHat3 f () a • logSoftmaxDensity muHat3 f ((), a)) =
      fun a ↦ (β * (hatZ β)⁻¹) * (fHat3 a.1 * Real.exp (β * fHat3 a.1)) -
        (Real.log (hatZ β) * (hatZ β)⁻¹) * Real.exp (β * fHat3 a.1) := by
    ext a
    rw [smul_eq_mul, softmaxDensity_def, logSoftmaxDensity_apply, hZ_eq, hf_val a]
    ring
  have hcont_f : Continuous (fun a : Set.Icc (0 : ℝ) 1 ↦ fHat3 a.1) :=
    continuous_fHat3.comp continuous_subtype_val
  have hint1 : Integrable (fun a : Set.Icc (0 : ℝ) 1 ↦
      fHat3 a.1 * Real.exp (β * fHat3 a.1)) muHat3 :=
    (hcont_f.mul (Real.continuous_exp.comp
      (continuous_const.mul hcont_f))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun a : Set.Icc (0 : ℝ) 1 ↦ Real.exp (β * fHat3 a.1)) muHat3 :=
    (Real.continuous_exp.comp (continuous_const.mul hcont_f)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [h_integrand, integral_sub (hint1.const_mul _) (hint2.const_mul _),
    integral_const_mul, integral_const_mul,
    integral_muHat3 (fun x ↦ fHat3 x * Real.exp (β * fHat3 x)),
    integral_muHat3 (fun x ↦ Real.exp (β * fHat3 x)), ← hatN_def, ← hatZ_def]
  field_simp

end HatIntegrals

/-! ### Asymptotic Expansions, Finite Limit `log 3`, and Counterexample Conclusion -/

section HatAsymptotics

private lemma exp_neg_two_mul_isBigO_zpow (k : ℕ) :
    (fun β : ℝ ↦ Real.exp (-2 * β)) =O[atTop] fun β ↦ β ^ (-(k : ℤ)) := by
  have h := (isLittleO_pow_exp_pos_mul_atTop k zero_lt_two).bound zero_lt_one
  refine IsBigO.of_bound 1 ?_
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with β hβ hβ1
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hpow_pos : 0 < β ^ k := pow_pos hβ_pos k
  rw [Real.norm_of_nonneg hpow_pos.le, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul] at hβ
  have hle : Real.exp (-2 * β) ≤ β ^ (-(k : ℤ)) := by
    rw [show (-2 * β : ℝ) = -(2 * β) by ring, Real.exp_neg, zpow_neg, zpow_natCast]
    exact inv_anti₀ hpow_pos hβ
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (zpow_nonneg hβ_pos.le _), one_mul]
  exact hle

private lemma zpow_isBigO_zpow {m n : ℤ} (hmn : m ≤ n) :
    (fun β : ℝ ↦ β ^ m) =O[atTop] fun β ↦ β ^ n := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ1
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  rw [Real.norm_of_nonneg (zpow_nonneg hβ_pos.le _),
    Real.norm_of_nonneg (zpow_nonneg hβ_pos.le _), one_mul]
  exact zpow_le_zpow_right₀ hβ1 hmn

private lemma log_one_add_sub_bounds {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ Real.log (1 + u) - (u - u ^ 2 / 2) ∧ Real.log (1 + u) - (u - u ^ 2 / 2) ≤ u ^ 3 / 3 := by
  let φ₁ : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  let φ₂ : ℝ → ℝ := fun t ↦ t ^ 3 / 3 - (Real.log (1 + t) - (t - t ^ 2 / 2))
  have hcont_log : ContinuousOn (fun t : ℝ ↦ Real.log (1 + t)) (Set.Ici 0) :=
    ContinuousOn.log (continuous_const.add continuous_id).continuousOn fun t ht ↦ by
      have ht0 : 0 ≤ t := ht; linarith
  have hφ₁_cont : ContinuousOn φ₁ (Set.Ici 0) :=
    hcont_log.sub (continuous_id.sub ((continuous_pow 2).div_const 2)).continuousOn
  have hφ₂_cont : ContinuousOn φ₂ (Set.Ici 0) :=
    (((continuous_pow 3).div_const 3).continuousOn).sub hφ₁_cont
  have hd₁ : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivAt φ₁ (1 / (1 + t) - (1 - t)) t := fun t ht ↦ by
    rw [interior_Ici] at ht
    have h1t : 1 + t ≠ 0 := by linarith [show (0 : ℝ) < t from ht]
    have hlog : HasDerivAt (fun x ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
      simpa [one_div] using ((hasDerivAt_id t).const_add 1).log h1t
    exact hlog.sub
      (((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by ring))
  have hd₂ : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivAt φ₂ (t ^ 2 - (1 / (1 + t) - (1 - t))) t := fun t ht ↦
    (((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by ring)).sub (hd₁ t ht)
  have hmono₁ : MonotoneOn φ₁ (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hφ₁_cont
      (fun t ht ↦ (hd₁ t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [(hd₁ t ht).deriv, interior_Ici] at *
        have hpos : 0 < 1 + t := by linarith [show (0 : ℝ) < t from ht]
        rw [show 1 / (1 + t) - (1 - t) = t ^ 2 / (1 + t) by field_simp [hpos.ne']; ring]
        exact div_nonneg (sq_nonneg t) hpos.le
  have hmono₂ : MonotoneOn φ₂ (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hφ₂_cont
      (fun t ht ↦ (hd₂ t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [(hd₂ t ht).deriv, interior_Ici] at *
        have ht0 : 0 < t := ht
        have hpos : 0 < 1 + t := by linarith
        rw [show t ^ 2 - (1 / (1 + t) - (1 - t)) = t ^ 3 / (1 + t) by
          field_simp [hpos.ne']; ring]
        exact div_nonneg (pow_nonneg ht0.le 3) hpos.le
  have h0₁ : φ₁ 0 = 0 := by simp [φ₁]
  have h0₂ : φ₂ 0 = 0 := by simp [φ₂]
  exact ⟨h0₁ ▸ hmono₁ (Set.mem_Ici.mpr le_rfl) hu hu,
    sub_nonneg.mp (h0₂ ▸ hmono₂ (Set.mem_Ici.mpr le_rfl) hu hu)⟩

private lemma inv_one_add_sub_bounds {u : ℝ} (hu : 0 ≤ u) :
    |(1 + u)⁻¹ - (1 - u + u ^ 2)| ≤ u ^ 3 := by
  have hpos : 0 < 1 + u := by linarith
  rw [show (1 + u)⁻¹ - (1 - u + u ^ 2) = -(u ^ 3) / (1 + u) by field_simp [hpos.ne']; ring,
    abs_div, abs_neg, abs_of_nonneg (pow_nonneg hu 3), abs_of_pos hpos]
  exact div_le_self (pow_nonneg hu 3) (by linarith)

/-- Third-order asymptotic expansion of `log Z_β` (`ex:hat_func`). -/
theorem hatLogZ_isBigO :
    (fun β ↦ Real.log (hatZ β) - (β - Real.log 3 + 1 / β - 1 / (2 * β ^ 2))) =O[atTop]
      fun β ↦ β ^ (-3 : ℤ) := by
  have h_inv_log : (fun β : ℝ ↦ Real.exp (-2 * β) / β) =O[atTop] fun β ↦ β ^ (-3 : ℤ) := by
    have hmul := (exp_neg_two_mul_isBigO_zpow 2).mul (isBigO_refl (fun β : ℝ ↦ β⁻¹) atTop)
    refine hmul.congr' (Eventually.of_forall fun β ↦ by simp [div_eq_mul_inv]) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with β _
    simp [zpow_neg]; ring
  have h_rem_sq : (fun β : ℝ ↦
      ((2 - Real.exp (-2 * β)) * Real.exp (-2 * β)) / (2 * β ^ 2)) =O[atTop]
      fun β ↦ β ^ (-3 : ℤ) := by
    have h_bdd : (fun β : ℝ ↦ ((2 - Real.exp (-2 * β)) * Real.exp (-2 * β)) / (2 * β ^ 2))
        =O[atTop] fun β ↦ Real.exp (-2 * β) * β ^ (-2 : ℤ) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ1
      have hβ : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
      have hexp_le1 : Real.exp (-2 * β) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h2e : |2 - Real.exp (-2 * β)| ≤ 2 :=
        abs_le.mpr ⟨by linarith, by linarith [Real.exp_pos (-2 * β)]⟩
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul,
        abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : 0 < 2 * β ^ 2),
        abs_of_pos (mul_pos (Real.exp_pos _) (zpow_pos hβ _)),
        show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_natCast]
      calc |2 - Real.exp (-2 * β)| * Real.exp (-2 * β) / (2 * β ^ 2)
          ≤ 2 * Real.exp (-2 * β) / (2 * β ^ 2) := by gcongr
        _ = Real.exp (-2 * β) * (β ^ 2)⁻¹ := by field_simp
    have hmul := (exp_neg_two_mul_isBigO_zpow 1).mul
      (isBigO_refl (fun β : ℝ ↦ β ^ (-2 : ℤ)) atTop)
    refine h_bdd.trans (hmul.congr' (Eventually.of_forall fun _ ↦ rfl) ?_)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with β _
    simp [zpow_neg]; ring
  have h_taylor : (fun β : ℝ ↦ Real.log (1 + (1 - Real.exp (-2 * β)) / β) -
      (((1 - Real.exp (-2 * β)) / β) - ((1 - Real.exp (-2 * β)) / β) ^ 2 / 2)) =O[atTop]
      fun β ↦ β ^ (-3 : ℤ) := by
    refine IsBigO.of_bound (1 / 3) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ1
    have hβ : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
    have hexp_le1 : Real.exp (-2 * β) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    set u : ℝ := (1 - Real.exp (-2 * β)) / β
    have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hexp_le1) hβ.le
    have hu_le : u ≤ β⁻¹ := by
      dsimp only [u]; rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hβ.le) (by linarith [Real.exp_pos (-2 * β)])
    have hbnd := log_one_add_sub_bounds hu0
    rw [Real.norm_of_nonneg hbnd.1, Real.norm_of_nonneg (zpow_nonneg hβ.le _),
      show (-3 : ℤ) = -(3 : ℕ) from rfl, zpow_neg, zpow_natCast]
    calc Real.log (1 + u) - (u - u ^ 2 / 2) ≤ u ^ 3 / 3 := hbnd.2
      _ ≤ (β⁻¹) ^ 3 / 3 := by gcongr
      _ = (1 / 3) * (β ^ 3)⁻¹ := by rw [inv_pow]; ring
  refine ((h_taylor.sub h_inv_log).add h_rem_sq).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ1
  have hβ : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hexp_le1 : Real.exp (-2 * β) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  set u : ℝ := (1 - Real.exp (-2 * β)) / β
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hexp_le1) hβ.le
  have h1u : 0 < 1 + u := by linarith
  have hlogZ : Real.log (hatZ β) = β - Real.log 3 + Real.log (1 + u) := by
    rw [hatZ_eq hβ, Real.log_mul (div_pos (Real.exp_pos β) (by norm_num)).ne' h1u.ne',
      Real.log_div (Real.exp_pos β).ne' (by norm_num), Real.log_exp]
  rw [hlogZ]
  dsimp only [u]
  field_simp [hβ.ne']
  ring

/-- Second-order asymptotic expansion of `log Z_β` (`ex:hat_func_short`). -/
theorem hatLogZ_isBigO_inv_sq :
    (fun β ↦ Real.log (hatZ β) - (β - Real.log 3 + 1 / β)) =O[atTop]
      fun β ↦ β ^ (-2 : ℤ) := by
  have h1 := hatLogZ_isBigO.trans (zpow_isBigO_zpow (by decide : (-3 : ℤ) ≤ -2))
  have h2 : (fun β : ℝ ↦ -(1 / (2 * β ^ 2))) =O[atTop] fun β ↦ β ^ (-2 : ℤ) := by
    refine ((isBigO_refl (fun β : ℝ ↦ β ^ (-2 : ℤ)) atTop).const_mul_left (-1 / 2 : ℝ)).congr'
      ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with β _
    simp [zpow_neg]; ring
  exact (h1.add h2).congr' (Eventually.of_forall fun β ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)

/-- Fourth-order asymptotic expansion of `E_{π_β}[f_θ] = N_β / Z_β` (`ex:hat_func`). -/
theorem hatExp_isBigO :
    (fun β ↦ hatN β / hatZ β - (1 - 1 / β ^ 2 + 1 / β ^ 3)) =O[atTop]
      fun β ↦ β ^ (-4 : ℤ) := by
  have hrhs : (fun β : ℝ ↦ 4 * Real.exp (-2 * β) + β ^ (-4 : ℤ)) =O[atTop]
      fun β ↦ β ^ (-4 : ℤ) :=
    ((exp_neg_two_mul_isBigO_zpow 4).const_mul_left 4).add
      (isBigO_refl (fun β : ℝ ↦ β ^ (-4 : ℤ)) atTop)
  have h_le : (fun β : ℝ ↦ hatN β / hatZ β - (1 - 1 / β ^ 2 + 1 / β ^ 3)) =O[atTop]
      fun β ↦ 4 * Real.exp (-2 * β) + β ^ (-4 : ℤ) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ1
    have hβ : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
    have hexp_pos : 0 < Real.exp (-2 * β) := Real.exp_pos _
    have hexp_le1 : Real.exp (-2 * β) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    set u : ℝ := (1 - Real.exp (-2 * β)) / β
    set v : ℝ := 1 / β
    have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hexp_le1) hβ.le
    have hv0 : 0 ≤ v := div_nonneg zero_le_one hβ.le
    have hv1 : v ≤ 1 := div_le_one_of_le₀ hβ1 hβ.le
    have h1u : 1 ≤ 1 + u := by linarith
    have h1v : 1 ≤ 1 + v := by linarith
    have h1u_pos : 0 < 1 + u := by linarith
    have h1v_pos : 0 < 1 + v := by linarith
    have hdiv : hatN β / hatZ β =
        (1 + v - v ^ 2 + Real.exp (-2 * β) * (v + v ^ 2)) / (1 + u) := by
      rw [hatN_eq hβ, hatZ_eq hβ, mul_div_mul_left _ _ (by positivity : Real.exp β / 3 ≠ 0)]
      simp only [u, v, one_div, inv_pow]
    have h_alg : hatN β / hatZ β - (1 - v ^ 2 + v ^ 3) =
        (1 + v - v ^ 2) * (Real.exp (-2 * β) / (β * (1 + u) * (1 + v))) +
        Real.exp (-2 * β) * (v + v ^ 2) / (1 + u) - v ^ 4 / (1 + v) := by
      rw [hdiv]
      field_simp [hβ.ne', h1u_pos.ne', h1v_pos.ne']
      dsimp only [u, v]; field_simp [hβ.ne']; ring
    have h1 : |1 + v - v ^ 2| ≤ 2 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have h2 : |Real.exp (-2 * β) / (β * (1 + u) * (1 + v))| ≤ Real.exp (-2 * β) := by
      rw [abs_div, abs_of_pos hexp_pos, abs_of_pos (mul_pos (mul_pos hβ h1u_pos) h1v_pos)]
      exact div_le_self hexp_pos.le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hβ1 h1u) h1v)
    have h3 : |Real.exp (-2 * β) * (v + v ^ 2) / (1 + u)| ≤ 2 * Real.exp (-2 * β) := by
      rw [abs_div, abs_mul, abs_of_pos hexp_pos, abs_of_pos h1u_pos]
      refine (div_le_self (mul_nonneg hexp_pos.le (abs_nonneg _)) h1u).trans ?_
      have hv_sq : |v + v ^ 2| ≤ 2 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      linarith [mul_le_mul_of_nonneg_left hv_sq hexp_pos.le]
    have h4 : |v ^ 4 / (1 + v)| ≤ β ^ (-4 : ℤ) := by
      rw [abs_div, abs_of_nonneg (pow_nonneg hv0 4), abs_of_pos h1v_pos]
      refine (div_le_self (pow_nonneg hv0 4) h1v).trans_eq ?_
      dsimp [v]; rw [one_div, inv_pow, ← zpow_natCast, ← zpow_neg]; rfl
    have h12 : |((1 + v - v ^ 2) * (Real.exp (-2 * β) / (β * (1 + u) * (1 + v))))| ≤
        2 * Real.exp (-2 * β) := by
      rw [abs_mul]
      exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hnorm : |hatN β / hatZ β - (1 - 1 / β ^ 2 + 1 / β ^ 3)| ≤
        4 * Real.exp (-2 * β) + β ^ (-4 : ℤ) := by
      rw [show 1 - 1 / β ^ 2 + 1 / β ^ 3 = 1 - v ^ 2 + v ^ 3 by dsimp [v]; ring, h_alg]
      have htri : |((1 + v - v ^ 2) * (Real.exp (-2 * β) / (β * (1 + u) * (1 + v))) +
          Real.exp (-2 * β) * (v + v ^ 2) / (1 + u)) - v ^ 4 / (1 + v)| ≤
          |(1 + v - v ^ 2) * (Real.exp (-2 * β) / (β * (1 + u) * (1 + v)))| +
          |Real.exp (-2 * β) * (v + v ^ 2) / (1 + u)| + |v ^ 4 / (1 + v)| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      linarith
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (add_nonneg (by positivity) (zpow_nonneg hβ.le _)),
      one_mul]
    exact hnorm
  exact h_le.trans hrhs

/-- Third-order asymptotic expansion of `β * E_{π_β}[f_θ]` (`ex:hat_func`). -/
theorem hatBetaExp_isBigO :
    (fun β ↦ β * (hatN β / hatZ β) - (β - 1 / β + 1 / β ^ 2)) =O[atTop]
      fun β ↦ β ^ (-3 : ℤ) := by
  have hmul := (isBigO_refl (fun β : ℝ ↦ β) atTop).mul hatExp_isBigO
  refine hmul.congr' ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ1
    have hβ : β ≠ 0 := (lt_of_lt_of_le zero_lt_one hβ1).ne'
    change β * (hatN β / hatZ β - (1 - 1 / β ^ 2 + 1 / β ^ 3)) =
      β * (hatN β / hatZ β) - (β - 1 / β + 1 / β ^ 2)
    field_simp
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ1
    have hβ : β ≠ 0 := (lt_of_lt_of_le zero_lt_one hβ1).ne'
    simp [zpow_neg]; field_simp

/-- Second-order asymptotic expansion of `β * E_{π_β}[f_θ]` (`ex:hat_func_short`). -/
theorem hatBetaExp_isBigO_inv_sq :
    (fun β ↦ β * (hatN β / hatZ β) - (β - 1 / β)) =O[atTop] fun β ↦ β ^ (-2 : ℤ) := by
  have h1 := hatBetaExp_isBigO.trans (zpow_isBigO_zpow (by decide : (-3 : ℤ) ≤ -2))
  have h2 : (fun β : ℝ ↦ (1 : ℝ) / β ^ 2) =O[atTop] fun β ↦ β ^ (-2 : ℤ) := by
    refine (isBigO_refl (fun β : ℝ ↦ β ^ (-2 : ℤ)) atTop).congr'
      ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with β _
    simp [zpow_neg]
  exact (h1.add h2).congr' (Eventually.of_forall fun β ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)

/-- Third-order asymptotic expansion `KL(π_{β θ} | μ) = log 3 - 2 / β + 3 / (2 β²) + O(β⁻³)`
(`ex:hat_func`). -/
theorem hatKL_isBigO_inv_cube :
    (fun β ↦
      (klDiv (piTheta muHat3 gHat3 measurable_gHat3 norm_gHat3_le_one (β • thetaHat3) ())
        muHat3).toReal - (Real.log 3 - 2 / β + 3 / (2 * β ^ 2))) =O[atTop]
      fun β ↦ β ^ (-3 : ℤ) := by
  refine (hatBetaExp_isBigO.sub hatLogZ_isBigO).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ1
  have hβ : β ≠ 0 := (lt_of_lt_of_le zero_lt_one hβ1).ne'
  rw [klDiv_piTheta_hat3 β]
  field_simp; ring

/-- Second-order asymptotic expansion `KL(π_{β θ} | μ) = log 3 - 2 / β + O(β⁻²)`
(`ex:hat_func_short`, `ex:hat_func`). -/
theorem hatKL_isBigO_inv_sq :
    (fun β ↦
      (klDiv (piTheta muHat3 gHat3 measurable_gHat3 norm_gHat3_le_one (β • thetaHat3) ())
        muHat3).toReal - (Real.log 3 - 2 / β)) =O[atTop]
      fun β ↦ β ^ (-2 : ℤ) := by
  have h1 := hatKL_isBigO_inv_cube.trans (zpow_isBigO_zpow (by decide : (-3 : ℤ) ≤ -2))
  have h2 : (fun β : ℝ ↦ (3 : ℝ) / (2 * β ^ 2)) =O[atTop] fun β ↦ β ^ (-2 : ℤ) := by
    refine ((isBigO_refl (fun β : ℝ ↦ β ^ (-2 : ℤ)) atTop).const_mul_left (3 / 2 : ℝ)).congr'
      ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with β _
    simp [zpow_neg]; ring
  exact (h1.add h2).congr' (Eventually.of_forall fun β ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)

/-- Finite limit `lim_{β → ∞} KL(π_{β θ} | μ) = log 3` (`ex:hat_func_short`, `ex:hat_func`). -/
theorem tendsto_hatKL_log_three :
    Tendsto (fun β : ℝ ↦
      (klDiv (piTheta muHat3 gHat3 measurable_gHat3 norm_gHat3_le_one (β • thetaHat3) ())
        muHat3).toReal)
      atTop (𝓝 (Real.log 3)) := by
  have hrem : Tendsto (fun β : ℝ ↦
      (klDiv (piTheta muHat3 gHat3 measurable_gHat3 norm_gHat3_le_one (β • thetaHat3) ())
        muHat3).toReal - (Real.log 3 - 2 / β))
      atTop (𝓝 0) :=
    hatKL_isBigO_inv_sq.trans_tendsto
      (tendsto_zpow_atTop_zero (𝕜 := ℝ) (by decide : (-2 : ℤ) < 0))
  have h2b : Tendsto (fun β : ℝ ↦ Real.log 3 - 2 / β) atTop (𝓝 (Real.log 3)) := by
    have hdiv : Tendsto (fun β : ℝ ↦ (2 : ℝ) / β) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id
    simpa only [sub_zero] using (tendsto_const_nhds (x := Real.log 3)).sub hdiv
  have hsum := hrem.add h2b
  simpa only [sub_add_cancel, zero_add] using hsum

/-- Failure of radial unboundedness in `(onesVec 4)ᗮ` without `AspSimplexMaxSet`
(`ex:hat_func_short`, `ex:hat_func`). -/
theorem not_radialUnbounded_klDiv_hat3 :
    ¬ Tendsto (fun θ ↦
        (klDiv (piTheta muHat3 gHat3 measurable_gHat3 norm_gHat3_le_one θ ()) muHat3).toReal)
      (Filter.comap (fun θ ↦ ‖perpOnes 4 θ‖) atTop) atTop := by
  intro h_tend
  have hperp : perpOnes 4 thetaHat3 = thetaHat3 := by
    rw [perpOnes_def, inner_thetaHat3_onesVec, mul_zero, zero_smul, sub_zero]
  have h_ray_tend :
      Tendsto (fun β : ℝ ↦ ‖perpOnes 4 (β • thetaHat3)‖) atTop atTop := by
    have h_eq :
        (fun β : ℝ ↦ ‖perpOnes 4 (β • thetaHat3)‖) =ᶠ[atTop] fun β : ℝ ↦ β * ‖thetaHat3‖ := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with β hβ
      rw [perpOnes_smul, hperp, norm_smul, Real.norm_of_nonneg hβ]
    rw [tendsto_congr' h_eq]
    exact tendsto_id.atTop_mul_const (norm_pos_iff.mpr thetaHat3_ne_zero)
  exact not_tendsto_atTop_of_tendsto_nhds tendsto_hatKL_log_three
    (h_tend.comp (tendsto_comap_iff.mpr h_ray_tend))

end HatAsymptotics

end Papers.arxiv_2605_24939

end
